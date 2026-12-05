"""Exhaustive check of mirror lemma T5.1 on 4x4 for three fixed-point-free involutions (oracle diagnostic measurement).
For every sigma-antisymmetric VALID position (reachability not required), every legal Black q:
  White sigma(q) legal  <=>  liberties of q's Black group != {sigma q}.
sigma: rot180 (q never adjacent to sigma q), left-right and up-down reflections (q ~ sigma q on the middle columns/rows).
"""
import sys, itertools
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import NB, bits, pc, groups, legal_mask
def valid(bm, wm):
    E = ~(bm | wm) & 0xFFFF
    return all(lib for _, lib in groups(bm, E)) and all(lib for _, lib in groups(wm, E))
SIG = {"rot180": lambda p: 15 - p,
       "reflect-LR": lambda p: (p // 4) * 4 + 3 - p % 4,
       "reflect-UD": lambda p: (3 - p // 4) * 4 + p % 4}
for name, s in SIG.items():
    assert all(s(s(p)) == p and s(p) != p for p in range(16))
    pairs = sorted({tuple(sorted((p, s(p)))) for p in range(16)})
    adjpairs = sum(1 for p, q in pairs if NB[p] >> q & 1)
    pos = legal = ma = mis = adjcase = 0
    for ch in itertools.product(range(3), repeat=8):
        bm = 0
        for (p, q), c in zip(pairs, ch):
            if c == 1: bm |= 1 << p
            elif c == 2: bm |= 1 << q
        wm = sum(1 << s(p) for p in bits(bm))
        if not valid(bm, wm): continue
        pos += 1
        E = ~(bm | wm) & 0xFFFF
        for q in bits(legal_mask(groups(bm, E), groups(wm, E), E)):
            legal += 1
            b2 = bm | 1 << q; E2 = E & ~(1 << q); m = s(q)
            lib_q = next(lib for g, lib in groups(b2, E2) if g >> q & 1)
            is_ma = lib_q == 1 << m
            ok = bool(legal_mask(groups(wm, E2), groups(b2, E2), E2) >> m & 1)
            ma += is_ma; mis += (ok == is_ma)
            if NB[q] >> m & 1: adjcase += 1
    print(f"{name}: adjacent pairs {adjpairs}/8, valid antisymmetric positions {pos}, legal Black moves {legal}, "
          f"of which q~sigma(q) {adjcase}, MA moves {ma}, lemma mismatches {mis}")
