"""R04-1: mirror with 1-swap re-pairing, and MA-cut test (oracle diagnostic measurement, not a proof).

Pairing strategy: White keeps a perfect matching pi of the empty points (initially sigma = rot180).
Black plays q -> default reply pi(q).  If White deviates with w != pi(q), the orphaned points pi(q), pi(w)
become partners (1-swap).  'fixed' = old R03 strategy (default 15-q always, pairing never updated).
Policy 'first': default forced whenever it wins; deviations chosen to minimise later deviations (tree count).
Horizon H9 (rank >= 9 handed to T1/A2).
Also: MA-cut test for the symmetric-origin deviations of the fixed mirror (R03 §3.3, 34 classes).
"""
import sys
from collections import Counter
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
import mirror_depth as M
from diag_lowrank import NB, bits, pc, groups, legal_mask, PERM, sq

sys.setrecursionlimit(20000)
SIGMA = tuple(15 - p for p in range(16))


def canon(bm, wm, pi, q=None):
    best = None
    for g in range(8):
        P = PERM[g]
        b2 = sum(1 << P[p] for p in bits(bm)); w2 = sum(1 << P[p] for p in bits(wm))
        pi2 = [-1] * 16
        for p in range(16):
            if pi[p] >= 0: pi2[P[p]] = P[pi[p]]
        k = (b2, w2, tuple(pi2), P[q] if q is not None else -1)
        if best is None or k < best: best = k
    return best


def run(mode):
    memoB, memoW = {}, {}
    def costB(bm, wm, pi):
        if M.horizon("H9", bm, wm): return 0
        k = canon(bm, wm, pi)
        if k in memoB: return memoB[k]
        bm, wm, pi = k[0], k[1], k[2]
        tot = sum(costW(bm | 1 << q, wm, q, pi) for q in bits(M.info(bm, wm)[2]))
        memoB[k] = tot
        return tot
    def after(pi, q, w):
        pi = list(pi)
        if mode == "fixed": return tuple(pi)
        a, b = pi[q], pi[w]
        pi[q] = pi[w] = -1
        if a != w:                                   # deviation: re-pair the orphans
            pi[a], pi[b] = b, a
        else:
            pi[a] = -1
        return tuple(pi)
    def default(pi, q):
        return (15 - q) if mode == "fixed" else pi[q]
    def costW(bm, wm, q, pi):
        if M.horizon("H9", bm, wm): return 0
        k = canon(bm, wm, pi, q)
        if k in memoW: return memoW[k][0]
        bm, wm, pi, q = k
        r = default(pi, q)
        wins = [v for v in bits(M.info(bm, wm)[2]) if M.val(bm, wm | 1 << v) == 2]
        if r in wins:
            best = (costB(bm, wm | 1 << r, after(pi, q, r)), r)
        else:
            best = None
            for v in wins:
                c = 1 + costB(bm, wm | 1 << v, after(pi, q, v))
                if best is None or c < best[0]: best = (c, v)
        memoW[k] = best
        return best[0]
    costB(0, 0, SIGMA)
    # extract strategy DAG
    seenB, seenW = set(), set(); exc = []; nodes = Counter(); posq = set(); exc_posq = set()
    stack = [("B", 0, 0, SIGMA, None)]
    while stack:
        kind, bm, wm, pi, q = stack.pop()
        if M.horizon("H9", bm, wm): continue
        if kind == "B":
            k = canon(bm, wm, pi)
            if k in seenB: continue
            seenB.add(k); bm, wm, pi = k[0], k[1], k[2]
            for q2 in bits(M.info(bm, wm)[2]): stack.append(("W", bm | 1 << q2, wm, pi, q2))
        else:
            k = canon(bm, wm, pi, q)
            if k in seenW: continue
            seenW.add(k); bm, wm, pi, q = k
            nodes[pc(bm | wm)] += 1
            posq.add(M.ckey(bm, wm, q))
            if k not in memoW: costW(bm, wm, q, pi)
            c, v = memoW[k]
            if v != default(pi, q):
                nxt = memoB.get(canon(bm, wm | 1 << v, after(pi, q, v)), 0) if not M.horizon("H9", bm, wm | 1 << v) else 0
                exc.append((pc(bm | wm), bm, wm, q, v, nxt == 0))
                exc_posq.add(M.ckey(bm, wm, q))
            stack.append(("B", bm, wm | 1 << v, after(pi, q, v), None))
    return exc, nodes, posq, exc_posq


def ma_points_after(bm, wm):
    """symmetric N (Black to move): union of {q*, sigma q*} over MA moves q* in the Black-only reach set M(N)."""
    pts = 0; seen = set(); st = [bm]
    while st:
        b = st.pop()
        if b in seen: continue
        seen.add(b); w = M.img(3, b); E = ~(b | w) & 0xFFFF
        for q in bits(legal_mask(groups(b, E), groups(w, E), E)):
            b2 = b | 1 << q; E2 = E & ~(1 << q)
            lib = next(l for g, l in groups(b2, E2) if g >> q & 1)
            if lib == 1 << (15 - q): pts |= (1 << q) | (1 << (15 - q))
            else: st.append(b2)
    return pts, len(seen)


def main():
    for mode in ("fixed", "repair"):
        exc, nodes, posq, exc_posq = run(mode)
        byr = Counter(e[0] for e in exc)
        last = sum(1 for e in exc if e[5])
        print(f"[{mode}] White decision nodes by rank {dict(sorted(nodes.items()))}  distinct (pos,q) {len(posq)}")
        print(f"   deviation nodes {len(exc)} by rank {dict(sorted(byr.items()))}; distinct (pos,q) classes {len(exc_posq)}; "
              f"deviations after which no further deviation is needed {last}")
    # MA-cut test on the fixed mirror's symmetric-origin deviations
    total, exc, _ = M.run_framed("H9", "first")
    hit = base = n = 0; detail = Counter()
    for r, bm, wm, q, v, cause, symb, wins in exc:
        if not symb: continue
        Pb = bm & ~(1 << q)                       # symmetric position before Black's q
        N_b = bm; N_w = wm | 1 << (15 - q)        # after the (losing) mirror reply: symmetric again
        pts, size = ma_points_after(N_b, N_w)
        E = ~(bm | wm) & 0xFFFF
        n += 1
        win_in = [w for w in wins if pts >> w & 1]
        hit += bool(pts >> v & 1)
        base += pc(pts & E) / max(pc(E), 1)
        detail[("chosen reply on an MA point", bool(pts >> v & 1))] += 1
        detail[("some winning reply on an MA point", bool(win_in))] += 1
        detail[("all winning replies on MA points", len(win_in) == len(wins))] += 1
    print(f"[MA-cut] symmetric-origin deviations {n}; chosen reply lies on {{q*, sigma q*}} of a reachable MA: {hit}; "
          f"random-point baseline {base:.1f}")
    for k in sorted(detail): print("   ", k, detail[k])


if __name__ == "__main__":
    main()
