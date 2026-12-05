"""R05-2b: mirror-based White strategies (fixed rot180 mirror / 1-swap re-pairing) on the ADOPTED and H8 horizons,
counted as DAG nodes (position, decision) merged by D8 and by R+ class (oracle diagnostic measurement)."""
import sys, json
from collections import Counter
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
import mirror_depth as M, r04_pairing as R
import r05_kernel as K          # covered(), rkey()  (importing runs nothing heavy: guarded below)
from diag_lowrank import bits, pc

def run(h, mode, collect=None):
    """collect: optional list receiving (bm, wm, chosen move) for every new D8 position of the strategy (R06)."""
    hor = lambda bm, wm: K.covered(h, bm, wm) is not None
    memoB, memoW = {}, {}
    def after(pi, q, w):
        pi = list(pi)
        if mode == "fixed": return tuple(pi)
        a, b = pi[q], pi[w]; pi[q] = pi[w] = -1
        if a != w: pi[a], pi[b] = b, a
        else: pi[a] = -1
        return tuple(pi)
    default = (lambda pi, q: 15 - q) if mode == "fixed" else (lambda pi, q: pi[q])
    def costB(bm, wm, pi):
        if hor(bm, wm): return 0
        k = R.canon(bm, wm, pi)
        if k in memoB: return memoB[k]
        bm, wm, pi = k[0], k[1], k[2]
        memoB[k] = sum(costW(bm | 1 << q, wm, q, pi) for q in bits(M.info(bm, wm)[2])); return memoB[k]
    def costW(bm, wm, q, pi):
        if hor(bm, wm): return 0
        k = R.canon(bm, wm, pi, q)
        if k in memoW: return memoW[k][0]
        bm, wm, pi, q = k
        r = default(pi, q); wins = [v for v in bits(M.info(bm, wm)[2]) if M.val(bm, wm | 1 << v) == 2]
        if r in wins: best = (costB(bm, wm | 1 << r, after(pi, q, r)), r)
        else: best = min((1 + costB(bm, wm | 1 << v, after(pi, q, v)), v) for v in wins)
        memoW[k] = best; return best[0]
    costB(0, 0, R.SIGMA)
    seenB, seenW = set(), set(); dec = set(); decR = set(); pos = set(); exc = 0; byr = Counter()
    st = [("B", 0, 0, R.SIGMA, None)]
    while st:
        kind, bm, wm, pi, q = st.pop()
        if hor(bm, wm): continue
        if kind == "B":
            k = R.canon(bm, wm, pi)
            if k in seenB: continue
            seenB.add(k); bm, wm, pi = k[0], k[1], k[2]
            for q2 in bits(M.info(bm, wm)[2]): st.append(("W", bm | 1 << q2, wm, pi, q2))
        else:
            k = R.canon(bm, wm, pi, q)
            if k in seenW: continue
            seenW.add(k); bm, wm, pi, q = k
            if k not in memoW: costW(bm, wm, q, pi)
            v = memoW[k][1]
            dec.add(M.ckey(bm, wm | 1 << v) + M.ckey(bm, wm))     # (position, resulting position) up to D8
            decR.add((K.rkey(bm, wm), K.rkey(bm, wm | 1 << v)))
            if M.ckey(bm, wm) not in pos:
                byr[pc(bm | wm)] += 1
                if collect is not None: collect.append((bm, wm, v))
            pos.add(M.ckey(bm, wm))
            exc += v != default(pi, q)
            st.append(("B", bm, wm | 1 << v, after(pi, q, v), None))
    return dict(history_nodes=len(seenW), positions_d8=len(pos), decisions_d8=len(dec), decisions_rplus=len(decR),
                deviations=exc, positions_by_rank=dict(sorted(byr.items())))

if __name__ == "__main__":
    out = {}
    for h in ("ADOPTED", "H8"):
        for mode in ("fixed", "repair"):
            out[f"{h}/{mode}"] = r = run(h, mode); print(h, mode, r, flush=True)
    json.dump(out, open("../data/r05_kernel_mirror.json", "w"), indent=1)
