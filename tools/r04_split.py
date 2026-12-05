"""R04-2b: how often does the R+ datum of an open position (rank <= 8) split into non-interacting parts?
(oracle diagnostic measurement) Parts = components of the graph on A with edges from Gamma and from co-membership in any
false record of either colour.  By T3 Theorem V validity factorises over parts, so the game is a disjunctive sum.
"""
import sys, struct
from collections import Counter
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import NB, bits, pc, decode
from check_rplus import datum
raw = open("../data/orbits_rank_le8.bin", "rb").read()
C = Counter(); sizes = Counter()
for k in range(0, len(raw), 8):
    i, rank, code, osz, _ = struct.unpack_from("<iBBBB", raw, k)
    if code == 3: continue
    d = datum(*decode(i)); A = d["A"]
    adj = {p: NB[p] & A for p in bits(A)}
    for X in (0, 1):
        for S in d["fal"][X]:
            for p in bits(S): adj[p] |= S & ~(1 << p)
    rest, parts = A, []
    while rest:
        s = rest & -rest; comp = s; fr = s
        while fr:
            p = (fr & -fr).bit_length() - 1; fr &= fr - 1
            nb = adj[p] & ~comp; comp |= nb; fr |= nb
        rest &= ~comp; parts.append(pc(comp))
    C[("positions", rank)] += osz
    if len(parts) >= 2:
        C[("split", rank)] += osz
        sizes[max(parts)] += osz
tot = sum(v for (a, r), v in C.items() if a == "positions"); sp = sum(v for (a, r), v in C.items() if a == "split")
for r in range(9):
    print(r, C[("positions", r)], C[("split", r)], "%.2f%%" % (100 * C[("split", r)] / max(C[("positions", r)], 1)))
print("total", tot, "split", sp, "%.2f%%" % (100 * sp / tot), "largest-part size among split:", dict(sorted(sizes.items())))
