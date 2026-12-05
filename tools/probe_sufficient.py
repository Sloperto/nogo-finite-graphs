"""Search for one-directional sufficient conditions (oracle diagnostic measurement, not a proof).
For every D8 orbit (data/orbits_all.bin) compute simple static features and look for
rules  feature-condition => WIN (or => LOSE)  with ZERO counterexamples over ALL 4x4 ranks,
then report their coverage inside rank <= 8.
Features (m = mover, o = opponent):
  Lm, Lo = legal counts; em, eo = exclusive legal points (legal for one colour only); s = shared legal
  eye_m, eye_o = empty points all of whose neighbours are stones of that colour
"""
import struct, sys, json
from collections import Counter, defaultdict
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import NB, bits, pc, decode, groups, legal_mask

raw = open(sys.argv[1] if len(sys.argv) > 1 else "../data/orbits_all.bin", "rb").read()
recs = [struct.unpack_from("<iBBBB", raw, k) for k in range(0, len(raw), 8)]
cell = defaultdict(lambda: [0, 0, 0, 0])  # feature -> [W_all, L_all, W_low, L_low] (state-weighted)
for i, rank, code, osz, _ in recs:
    bm, wm = decode(i)
    E = ~(bm | wm) & 0xFFFF
    gB, gW = groups(bm, E), groups(wm, E)
    LB, LW = legal_mask(gB, gW, E), legal_mask(gW, gB, E)
    blk = pc(bm) == pc(wm)
    Lm, Lo = (LB, LW) if blk else (LW, LB)
    mm, om = (bm, wm) if blk else (wm, bm)
    eye_m = sum(1 for p in bits(E) if NB[p] & ~mm == 0)
    eye_o = sum(1 for p in bits(E) if NB[p] & ~om == 0)
    f = (pc(Lm & ~Lo), pc(Lo & ~Lm), pc(Lm & Lo), eye_m, eye_o)
    c = cell[f]
    win = code == 1
    c[0 if win else 1] += osz
    if rank <= 8:
        c[2 if win else 3] += osz

LOW = sum(c[2] + c[3] for c in cell.values())
out = {"low_total": LOW}

def test(name, pred, target_win):
    ce = cov = cov_all = 0
    for f, c in cell.items():
        if pred(*f):
            ce += c[1] if target_win else c[0]
            cov += c[2] if target_win else c[3]
            cov_all += c[0] if target_win else c[1]
    out[name] = {"counterexamples_all_ranks": ce, "covered_rank_le8": cov, "covered_all": cov_all}
    print(f"{name:55s} ce={ce:9d}  cover(rank<=8)={cov:8d} ({100*cov/LOW:.3f}%)  cover(all)={cov_all}")

print("--- WIN-direction candidates (mover wins)")
test("Lo == 0 and Lm >= 1  (opponent already frozen out)", lambda em, eo, s, ym, yo: eo + s == 0 and em >= 1, True)
for k in range(1, 6):
    test(f"em >= eo + s + {k}", lambda em, eo, s, ym, yo, k=k: em >= eo + s + k, True)
for k in range(0, 6):
    test(f"em - eo >= {k} (any s)", lambda em, eo, s, ym, yo, k=k: em - eo >= k, True)
for k in range(1, 4):
    test(f"eye_m - eye_o >= {k}", lambda em, eo, s, ym, yo, k=k: ym - yo >= k, True)
print("--- LOSE-direction candidates (mover loses)")
test("Lm == 0 (terminal)", lambda em, eo, s, ym, yo: em + s == 0, False)
for k in range(0, 6):
    test(f"eo >= em + s + {k}", lambda em, eo, s, ym, yo, k=k: eo >= em + s + k, False)
for k in range(1, 6):
    test(f"eo - em >= {k} (any s)", lambda em, eo, s, ym, yo, k=k: eo - em >= k, False)

# pure cells (zero counterexample over all ranks) and their rank<=8 coverage
pureW = sum(c[2] for c in cell.values() if c[1] == 0)
pureL = sum(c[3] for c in cell.values() if c[0] == 0)
out["pure_cells_rank_le8"] = {"win": pureW, "lose": pureL, "cells": len(cell)}
print(f"--- pure (em,eo,s,eye_m,eye_o) cells over all ranks: rank<=8 coverage WIN {pureW}, LOSE {pureL}; total cells {len(cell)}")
json.dump(out, open("../data/probe_sufficient.json", "w"), indent=1)
