"""R05-2: size of a minimal White winning strategy DAG from the empty 4x4 board (oracle diagnostic measurement, not a proof).

White decision nodes = positions with White to move inside the strategy (decision depends on the position only).
Leaves (handed to adopted theorems):
  T1  : physical empties <= 7 (rank >= 9)                      [A2]
  A3  : |A| <= 6, or |A| = 7 with T_B = T_W = empty            [T3]
  T52 : Black to move, sigma-antisymmetric for a fixed-point-free involution sigma (rot180, LR, UD reflection)
        and the pure sigma-mirror strategy wins (no MA reachable)  [T5.2]
Horizon sets:  ADOPTED = T1 + A3 + T52 ;  ADOPTED-noT52 ;  H8 = |A| <= 8 (+T52)  (hypothetical NoGo8+)
Minimisation: tree-count DP, then iterated reweighting (nodes already in the DAG cost 0) to favour reuse.
Merging: D8 classes, and (optionally) R+ classes (T2): DP memo keyed by the R+ canonical key.
The result is an UPPER BOUND on the minimum (heuristic), not a proven minimum.
"""
import sys, json
from functools import lru_cache
from collections import Counter
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
import mirror_depth as M
from diag_lowrank import bits, pc, groups, legal_mask
from check_rplus import datum, key_of

sys.setrecursionlimit(50000)
SIGMAS = {"rot180": [15 - p for p in range(16)],
          "LR": [(p // 4) * 4 + 3 - p % 4 for p in range(16)],
          "UD": [(3 - p // 4) * 4 + p % 4 for p in range(16)]}
def simg(s, m): return sum(1 << s[p] for p in bits(m))

@lru_cache(None)
def mirror_wins(sname, bm):
    s = SIGMAS[sname]; wm = simg(s, bm); E = ~(bm | wm) & 0xFFFF
    for q in bits(legal_mask(groups(bm, E), groups(wm, E), E)):
        b2 = bm | 1 << q; E2 = E & ~(1 << q)
        lib = next(l for g, l in groups(b2, E2) if g >> q & 1)
        if lib == 1 << s[q]: return False
        if not mirror_wins(sname, b2): return False
    return True

def t52(bm, wm):
    if pc(bm) != pc(wm): return False
    return any(simg(s, bm) == wm and mirror_wins(n, bm) for n, s in SIGMAS.items())

def covered(h, bm, wm):
    a, tnz, _ = M.info(bm, wm)
    if h == "H8":
        if a <= 8: return "H8"
    else:
        if pc(bm | wm) >= 9: return "T1"
        if a <= 6 or (a == 7 and not tnz): return "A3"
    if h != "ADOPTED-noT52" and t52(bm, wm): return "T52"
    return None

_rk = {}
def rkey(bm, wm):
    k = M.ckey(bm, wm)
    if k not in _rk: _rk[k] = key_of(datum(*k[:2]))
    return _rk[k]

def solve(h, merge, iters=4, seed=None, prefer=None):
    keyf = (lambda bm, wm: rkey(bm, wm)) if merge == "R+" else (lambda bm, wm: M.ckey(bm, wm))
    inDAG = set(seed or ())
    best = None
    for it in range(iters):
        memoB, memoW = {}, {}
        def costB(bm, wm):
            if covered(h, bm, wm): return 0
            k = keyf(bm, wm)
            if k in memoB: return memoB[k]
            memoB[k] = 0                                  # cycle guard (cannot occur: stones only increase)
            tot = sum(costW(bm | 1 << q, wm) for q in bits(M.info(bm, wm)[2]))
            memoB[k] = tot
            return tot
        def costW(bm, wm):
            if covered(h, bm, wm): return 0
            k = keyf(bm, wm)
            if k in memoW: return memoW[k][0]
            wins = [v for v in bits(M.info(bm, wm)[2]) if M.val(bm, wm | 1 << v) == 2]
            assert wins
            base = 0 if k in inDAG else 1
            c = min(base + costB(bm, wm | 1 << v) for v in wins)
            memoW[k] = (c, None)
            return c
        def choose(bm, wm):     # decision in THIS frame (memo costs are frame-independent)
            wins = [v for v in bits(M.info(bm, wm)[2]) if M.val(bm, wm | 1 << v) == 2]
            pref = prefer(bm, wm) if prefer else None
            return min((costB(bm, wm | 1 << v), v != pref, v) for v in wins)[2]
        costB(0, 0)
        # extract DAG
        seenB, nodes = set(), {}
        st = [(0, 0)]
        leaves = Counter()
        while st:
            bm, wm = st.pop()
            cv = covered(h, bm, wm)
            if cv: leaves[cv] += 1; continue
            kb = keyf(bm, wm)
            if kb in seenB: continue
            seenB.add(kb)
            for q in bits(M.info(bm, wm)[2]):
                b2 = bm | 1 << q
                cw = covered(h, b2, wm)
                if cw: leaves[cw] += 1; continue
                kw = keyf(b2, wm)
                if kw in nodes: continue
                v = choose(b2, wm)
                nodes[kw] = (pc(b2 | wm), b2, wm, v)
                st.append((b2, wm | 1 << v))
        d8 = {M.ckey(b, w) for _, b, w, _ in nodes.values()}
        rp = {rkey(b, w) for _, b, w, _ in nodes.values()}
        byr = Counter(r for r, _, _, _ in nodes.values())
        res = dict(iteration=it, white_nodes=len(nodes), d8_classes=len(d8), rplus_classes=len(rp),
                   by_rank=dict(sorted(byr.items())), leaf_hits=dict(leaves), black_nodes=len(seenB))
        print(h, merge, res, flush=True)
        if best is None or res["white_nodes"] < best["white_nodes"]: best = res
        if set(nodes) == inDAG: break
        inDAG = set(nodes)
    return best

def main():
  out = {}
  for h in ("ADOPTED", "ADOPTED-noT52", "H8"):
    for merge in ("D8", "R+"):
        out[f"{h}/{merge}"] = solve(h, merge)
  json.dump(out, open("../data/r05_kernel.json", "w"), indent=1)
  print(json.dumps(out, indent=1))

if __name__ == "__main__":
    main()
