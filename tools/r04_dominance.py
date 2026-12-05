"""R04-2: equivalent / dominated moves in open positions rank <= 8 (oracle diagnostic measurement, not a proof).

For each D8 orbit representative P (rank <= 8) with mover X and legal moves L:
  (E1) D8-equivalent moves: children with the same canonical position (stabiliser of P).
  (E2) R+-equivalent moves: children with isomorphic R+ data (T2, exact) — removable without loss.
  (SD) candidate structural dominance  a >= b  (a at least as good as b for X):
       SD1: L_Y(P+a) - {b} is a subset of L_Y(P+b) - {a}  and  L_X(P+a) - {b} contains L_X(P+b) - {a}
       tested for counterexamples (b wins for X but a loses) over every ordered pair of non-equivalent moves.
       SD2: opponent legal sets equal (after removing a, b) and SD1;  SD3: both legal sets equal (value must agree?)
  (UB) value upper bound: fraction of legal moves that are losing in a winning position (what ANY sound pruning
       could remove at most, keeping one winning move: counted separately).
Usage: python r04_dominance.py [stride]     (stride > 1 samples every k-th representative)
"""
import sys, struct, json, time
from collections import Counter
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import NB, bits, pc, decode, groups, legal_mask, PERM
from check_rplus import datum, key_of

stride = int(sys.argv[1]) if len(sys.argv) > 1 else 1
TBL = open("../data/values_3pow16.bin", "rb").read()
P3 = [3 ** p for p in range(16)]
idx = lambda bm, wm: sum(P3[p] for p in bits(bm)) + sum(2 * P3[p] for p in bits(wm))
raw = open("../data/orbits_rank_le8.bin", "rb").read()
recs = [struct.unpack_from("<iBBBB", raw, k) for k in range(0, len(raw), 8)][::stride]

def canonpos(bm, wm):
    return min((sum(1 << PERM[g][p] for p in bits(bm)), sum(1 << PERM[g][p] for p in bits(wm))) for g in range(8))

def legal_sets(bm, wm):
    E = ~(bm | wm) & 0xFFFF; gB, gW = groups(bm, E), groups(wm, E)
    return legal_mask(gB, gW, E), legal_mask(gW, gB, E)

S = Counter(); byrank = {}
t0 = time.time()
for n, (i, rank, code, osz, _) in enumerate(recs):
    if code == 3: continue                     # terminal
    bm, wm = decode(i)
    X = 0 if pc(bm) == pc(wm) else 1
    LB, LW = legal_sets(bm, wm)
    moves = list(bits(LB if X == 0 else LW))
    ch = []
    for a in moves:
        b2, w2 = (bm | 1 << a, wm) if X == 0 else (bm, wm | 1 << a)
        v = TBL[idx(b2, w2)]                    # value for Y (to move): 2 = Y loses = a wins for X
        lb, lw = legal_sets(b2, w2)
        ch.append(dict(a=a, win=(v == 2), cp=canonpos(b2, w2), key=key_of(datum(b2, w2)),
                       LX=(lb if X == 0 else lw), LY=(lw if X == 0 else lb)))
    m = len(ch)
    r = byrank.setdefault(rank, Counter())
    r["positions"] += osz; r["moves"] += osz * m
    r["D8-redundant moves"] += osz * (m - len({c["cp"] for c in ch}))
    r["R+-redundant moves"] += osz * (m - len({c["key"] for c in ch}))
    wins = [c for c in ch if c["win"]]
    if wins:
        r["losing moves in winning positions"] += osz * (m - len(wins))
    # SD1 over ordered pairs of non-R+-equivalent moves
    for x in ch:
        for y in ch:
            if x is y or x["key"] == y["key"]: continue
            bx, by = 1 << x["a"], 1 << y["a"]
            if ((x["LY"] & ~by) & ~(y["LY"] & ~bx)) == 0 and ((y["LX"] & ~bx) & ~(x["LX"] & ~by)) == 0:
                S["SD1 pairs"] += osz
                if y["win"] and not x["win"]: S["SD1 counterexamples"] += osz
                elif not y["win"]: S["SD1 pairs pruning a losing move"] += osz
                eqY = (x["LY"] & ~by) == (y["LY"] & ~bx); eqX = (x["LX"] & ~by) == (y["LX"] & ~bx)
                if eqY:
                    S["SD2 (opponent legal sets equal) pairs"] += osz
                    if y["win"] and not x["win"]: S["SD2 counterexamples"] += osz
                if eqY and eqX:
                    S["SD3 (both legal sets equal) pairs"] += osz
                    if y["win"] != x["win"]: S["SD3 value differs"] += osz
    if n % 20000 == 0: print(n, round(time.time() - t0), "s", flush=True)
tot = Counter()
for r in byrank.values(): tot.update(r)
out = {"stride": stride, "by_rank": {k: dict(v) for k, v in sorted(byrank.items())}, "total": dict(tot), "SD1": dict(S)}
json.dump(out, open(f"../data/r04_dominance_s{stride}.json", "w"), indent=1)
print(json.dumps(out, indent=1))
