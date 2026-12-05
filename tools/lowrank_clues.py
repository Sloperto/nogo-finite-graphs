"""Low-rank structure clues (oracle diagnostic measurement, not a proof).
Part 1: rank-2 Black LOSE positions and White's winning replies; rank 1-4 bias.
Usage: python lowrank_clues.py [values_3pow16.bin]
"""
import sys, itertools
from collections import Counter, defaultdict
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import NB, bits, pc, groups, legal_mask, PERM, sq

T = open(sys.argv[1] if len(sys.argv) > 1 else "../data/values_3pow16.bin", "rb").read()
P3 = [3 ** p for p in range(16)]
idx = lambda bm, wm: sum(P3[p] for p in bits(bm)) + sum(2 * P3[p] for p in bits(wm))


def canon_pos(bm, wm):
    best = None
    for g in range(8):
        b2 = sum(1 << PERM[g][p] for p in bits(bm)); w2 = sum(1 << PERM[g][p] for p in bits(wm))
        k = (b2, w2)
        if best is None or k < best: best = k
    return best


def show(bm, wm):
    rows = []
    for r in range(3, -1, -1):
        rows.append("".join("B" if bm >> (r * 4 + c) & 1 else "W" if wm >> (r * 4 + c) & 1 else "." for c in range(4)))
    return "/".join(rows)


print("== rank 1: White to move after Black's first stone")
for p in range(16):
    pass
first = {}
for p in range(16):
    bm = 1 << p
    wins = [q for q in range(16) if q != p and T[idx(bm, 1 << q)] == 2]  # White reply q leaves Black LOSE
    first[p] = wins
cls = {}
for p in range(16):
    k = canon_pos(1 << p, 0)
    cls.setdefault(k, []).append(p)
for k, ps in cls.items():
    p = ps[0]
    print(f"Black first move {sq(p)} (class size {len(ps)}): White winning replies {[sq(q) for q in first[p]]}"
          f" | 180-rot point {sq(15 - p)}")
tot = sum(len(v) for v in first.values())
print("total rank-2 Black-LOSE positions:", tot)
rel = Counter()
for p, ws in first.items():
    for q in ws:
        dr, dc = q // 4 - p // 4, q % 4 - p % 4
        rel["rot180" if q == 15 - p else f"d=({dr},{dc})"] += 1
print("geometry of (Black p, White winning reply q):", dict(rel))

print("\n== rank 3 (White to move) and rank 4 (Black to move) value split by first two moves' class")
for rank_pair in ((3,), (4,)):
    pass
# rank-4 LOSE positions: fraction that are rot180+colour-swap symmetric, fraction where both White stones answer at rot180
r4 = Counter()
for b1, b2 in itertools.combinations(range(16), 2):
    for w1, w2 in itertools.combinations([q for q in range(16) if q not in (b1, b2)], 2):
        bm = (1 << b1) | (1 << b2); wm = (1 << w1) | (1 << w2)
        v = T[idx(bm, wm)]
        if v == 0: continue
        sym = {15 - b1, 15 - b2} == {w1, w2}
        r4[(v, sym)] += 1
print("rank 4 (Black to move): (value 1=WIN 2=LOSE, rot180-symmetric) ->", dict(r4))

print("\n== rank-2 Black WIN positions (B p, W q, q != rot(p)): Black's winning moves vs candidate rules")
rules = Counter(); n2 = 0
for p in range(16):
    for q in range(16):
        if q == p or q == 15 - p: continue
        bm, wm = 1 << p, 1 << q
        if T[idx(bm, wm)] != 1: continue
        n2 += 1
        E = ~(bm | wm) & 0xFFFF
        wins = {m for m in bits(legal_mask(groups(bm, E), groups(wm, E), E)) if T[idx(bm | 1 << m, wm)] == 2}
        rules["count=%d" % len(wins)] += 1
        if (15 - q) in wins: rules["rot(q) wins"] += 1
        if (15 - p) in wins: rules["rot(p) wins"] += 1
print(n2, dict(rules))

print("\n== mirror line depth: after B p, W rot(p), B q (rank 3): White's winning replies")
stat = Counter()
for p in range(16):
    for q in range(16):
        if q in (p, 15 - p): continue
        bm, wm = (1 << p) | (1 << q), 1 << (15 - p)
        if T[idx(bm, wm)] == 0: continue
        E = ~(bm | wm) & 0xFFFF
        legal = bits(legal_mask(groups(wm, E), groups(bm, E), E))
        wins = {m for m in legal if T[idx(bm, wm | 1 << m)] == 2}
        stat["White WIN" if wins else "White LOSE"] += 1
        stat["mirror rot(q) wins" if (15 - q) in wins else "mirror fails"] += 1
        stat["unique=%s" % (wins == {15 - q})] += 1
print(dict(stat))

print("\n== mirror failures at rank 3 (B p, W rot p, B q where W rot q LOSES), by D8 class")
seen = {}
for p in range(16):
    for q in range(16):
        if q in (p, 15 - p): continue
        bm, wm = (1 << p) | (1 << q), 1 << (15 - p)
        if T[idx(bm, wm)] == 0: continue
        E = ~(bm | wm) & 0xFFFF
        legal = list(bits(legal_mask(groups(wm, E), groups(bm, E), E)))
        wins = [m for m in legal if T[idx(bm, wm | 1 << m)] == 2]
        if (15 - q) in wins: continue
        k = canon_pos(bm, wm)
        if k in seen: seen[k][0] += 1; continue
        seen[k] = [1, f"B{sq(p)} W{sq(15-p)} B{sq(q)}", show(bm, wm), [sq(m) for m in wins]]
for k, (n, line, board, wins) in seen.items():
    print(f"  class x{n}: {line}  board(row4..1)={board}  White winning replies={wins}")
