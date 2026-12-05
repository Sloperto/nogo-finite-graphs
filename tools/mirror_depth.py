"""180-degree mirror strategy with exceptions, up to an adopted horizon (oracle diagnostic measurement, not a proof).

White strategy: after Black plays q, White answers the 180-degree point m = 15 - q ("mirror") when that move is
legal and keeps White winning; otherwise White plays another winning move ("exception").
The tree is cut at a horizon where an (adopted or hypothetical) theorem takes over:
  H9   : physical empties <= 7 (rank >= 9)                      -> T1 (A2), adopted
  H9A3 : H9, or |A| <= 6, or |A| = 7 with T_B = T_W = empty     -> A2 o R+ via one-frozen-point realisation (R03 §2.1)
  H8   : |A| <= 8                                                 -> NoGo8+ (hypothetical, not a theorem)
Two exception policies:
  first : mirror is forced whenever it wins; exception replies are chosen to minimise later exceptions
  free  : any winning move; minimise the number of non-mirror White decisions (mirror costs 0)
Exceptions are counted as distinct White decision nodes (position after Black's move, Black's move q),
and as D8 classes of such nodes. Minimisation is by tree count (heuristic for the DAG count).
Usage: python mirror_depth.py [values_3pow16.bin] > report
"""
import sys, json
from collections import Counter, defaultdict
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import NB, bits, pc, groups, legal_mask, PERM, sq

sys.setrecursionlimit(10000)
TBL = open(sys.argv[1] if len(sys.argv) > 1 else "../data/values_3pow16.bin", "rb").read()
P3 = [3 ** p for p in range(16)]
idx = lambda bm, wm: sum(P3[p] for p in bits(bm)) + sum(2 * P3[p] for p in bits(wm))
val = lambda bm, wm: TBL[idx(bm, wm)]          # 1 mover WIN, 2 mover LOSE, 0 unreachable

_info = {}
def info(bm, wm):
    """(|A|, T nonempty, legal mask of the mover)"""
    k = (bm, wm)
    if k in _info: return _info[k]
    E = ~(bm | wm) & 0xFFFF
    gB, gW = groups(bm, E), groups(wm, E)
    LB, LW = legal_mask(gB, gW, E), legal_mask(gW, gB, E)
    A = LB | LW; Z = E & ~A
    tnz = any(NB[u] & Z for u in bits(A)) or any((lib & Z) and (lib & A) for _, lib in gB + gW)
    r = (pc(A), tnz, LB if pc(bm) == pc(wm) else LW)
    _info[k] = r
    return r

def horizon(name, bm, wm):
    a, tnz, _ = info(bm, wm)
    if name == "H9": return pc(bm | wm) >= 9
    if name == "H9A3": return pc(bm | wm) >= 9 or a <= 6 or (a == 7 and not tnz)
    if name == "H8": return a <= 8
    raise ValueError(name)

def img(g, m): return sum(1 << PERM[g][p] for p in bits(m))
def ckey(bm, wm, q=None):
    best = None
    for g in range(8):
        k = (img(g, bm), img(g, wm), PERM[g][q] if q is not None else -1)
        if best is None or k < best: best = k
    return best
def symmetric(bm, wm):  # rot180 + colour swap invariant
    return img(3, bm) == wm and img(3, wm) == bm

def show(bm, wm):
    return "/".join("".join("B" if bm >> (r * 4 + c) & 1 else "W" if wm >> (r * 4 + c) & 1 else "." for c in range(4))
                    for r in range(3, -1, -1))

assert all(PERM[3][p] == 15 - p for p in range(16)), "PERM[3] must be the 180-degree rotation"


def main():
    out = {}
    for hname in ("H9", "H9A3", "H8"):
        for policy in ("first", "free"):
            total, exc, nodesW = run_framed(hname, policy)
            cls = defaultdict(list)
            for e in exc:
                r, bm, wm, q, v, cause, symb, wins = e
                cls[ckey(bm, wm, q)].append(e)
            byr = Counter(e[0] for e in exc)
            byr_cls = Counter(v[0][0] for v in cls.values())
            causes = Counter((e[5], e[6]) for e in exc)
            out[f"{hname}/{policy}"] = {"tree_cost": total, "white_nodes_by_rank": dict(sorted(nodesW.items())),
                                       "exception_nodes": len(exc), "exception_classes": len(cls),
                                       "exception_nodes_by_rank": dict(sorted(byr.items())),
                                       "exception_classes_by_rank": dict(sorted(byr_cls.items())),
                                       "causes(cause,symmetric_before)": {f"{a},{b}": c for (a, b), c in causes.items()}}
            print(f"== {hname} / {policy}: tree_cost={total} white_nodes={dict(sorted(nodesW.items()))} "
                  f"exceptions nodes={len(exc)} classes={len(cls)} by rank(classes)={dict(sorted(byr_cls.items()))}")
            print("   causes:", dict(causes))
            if hname == "H9" and policy in ("first", "free"):
                for k, es in sorted(cls.items(), key=lambda kv: (kv[1][0][0], kv[0])):
                    r, bm, wm, q, v, cause, symb, wins = es[0]
                    print(f"   r{r} x{len(es)} B{sq(q)} -> W{sq(v)} (mirror {sq(15 - q)} {cause}, sym_before={symb}) "
                          f"board={show(bm, wm)} wins={[sq(w) for w in wins]}")
    json.dump(out, open("../data/mirror_depth.json", "w"), indent=1)


def run_framed(hname, policy):
    """Self-contained version: memo keyed by canonical node, reply stored in canonical frame."""
    memoB, memoW = {}, {}
    def canon_with_g(bm, wm, q=None):
        best = None
        for g in range(8):
            k = (img(g, bm), img(g, wm), PERM[g][q] if q is not None else -1)
            if best is None or k < best[0]: best = (k, g)
        return best
    def costB(bm, wm):
        if horizon(hname, bm, wm): return 0
        k, g = canon_with_g(bm, wm)
        if k in memoB: return memoB[k]
        bm, wm = k[0], k[1]                              # work in the canonical frame
        tot = sum(costW(bm | 1 << q, wm, q) for q in bits(info(bm, wm)[2]))
        memoB[k] = tot
        return tot
    def costW(bm, wm, q):
        if horizon(hname, bm, wm): return 0
        k, g = canon_with_g(bm, wm, q)
        if k in memoW: return memoW[k][0]
        bm, wm, q = k
        m = 15 - q
        wins = [v for v in bits(info(bm, wm)[2]) if val(bm, wm | 1 << v) == 2]
        assert wins
        if policy == "first" and m in wins:
            best = (costB(bm, wm | 1 << m), m)
        else:
            best = None
            for v in wins:
                c = costB(bm, wm | 1 << v) + (0 if v == m else 1)
                if best is None or c < best[0] or (c == best[0] and v == m): best = (c, v)
        memoW[k] = best
        return best[0]
    total = costB(0, 0)
    seenB, seenW = set(), set(); exc = []; nodesW = Counter()
    stack = [("B", 0, 0, None, None)]
    while stack:
        kind, bm, wm, q, symb = stack.pop()
        if horizon(hname, bm, wm): continue
        if kind == "B":
            k, g = canon_with_g(bm, wm)
            if k in seenB: continue
            seenB.add(k); bm, wm = k[0], k[1]
            sb = symmetric(bm, wm)
            for q2 in bits(info(bm, wm)[2]): stack.append(("W", bm | 1 << q2, wm, q2, sb))
        else:
            k, g = canon_with_g(bm, wm, q)
            if k in seenW: continue
            seenW.add(k); bm, wm, q = k
            nodesW[pc(bm | wm)] += 1
            v = memoW[k][1] if k in memoW else (costW(bm, wm, q), memoW[k][1])[1]
            m = 15 - q
            if v != m:
                wins = tuple(sorted(w for w in bits(info(bm, wm)[2]) if val(bm, wm | 1 << w) == 2))
                if (bm | wm) >> m & 1: cause = "occupied"
                elif not (info(bm, wm)[2] >> m & 1): cause = "illegal"
                else: cause = "legal-losing"
                exc.append((pc(bm | wm), bm, wm, q, v, cause, symb, wins))
            stack.append(("B", bm, wm | 1 << v, None, None))
    return total, exc, nodesW


if __name__ == "__main__":
    main()
