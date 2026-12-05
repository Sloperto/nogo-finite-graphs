"""Random finite simple graph positions for gate8 'E' lines (samples for oracle diagnostics).
Built to contain size-4 (and larger) false records and nonempty safe sets T_B, T_W:
  - n_act empties with random empty-empty edges
  - 0-2 frozen gadgets f (+ single-liberty stones b0, w0 touching only f), f joined to random empties
  - single-stone groups of random colour with random liberty sets (sizes 1..6, weight on 3-5),
    some also touching a frozen point (true records); a few same-colour stone-stone edges (merged groups)
Usage: python mkgeneral.py SEED COUNT [tight|big] > file
  tight: sparser empty-empty edges, more stones, smaller liberty sets -> many early terminations (T6 check)
  big  : 9-12 active points (R06 monotonicity check; too large for the physical brute force of gate8/t6check)
"""
import random, sys
seed, count = int(sys.argv[1]), int(sys.argv[2])
tight = len(sys.argv) > 3 and sys.argv[3] == 'tight'
big = len(sys.argv) > 3 and sys.argv[3] == 'big'
rng = random.Random(seed)
for _ in range(count):
    na = rng.choice([9, 10, 11, 12] if big else [7, 8, 8, 8])
    pe = rng.uniform(0.0, 0.12) if tight else rng.uniform(0.0, 0.35)
    V = list(range(na)); col = ['.'] * na; E = set()
    for a in range(na):
        for b in range(a + 1, na):
            if rng.random() < pe: E.add((a, b))
    frozen = []
    for _g in range(rng.choices([0, 1, 2], [0.25, 0.5, 0.25])[0]):
        f = len(col); col += ['.', 'B', 'W']; E.add((f, f + 1)); E.add((f, f + 2)); frozen.append(f)
        pf = rng.uniform(0.05, 0.3)
        for a in range(na):
            if rng.random() < pf: E.add((a, f))
    stones = []
    for _s in range(rng.randint(7, 13) if tight else rng.randint(3, 9)):
        g = len(col); c = rng.choice('BW'); col.append(c); stones.append(g)
        k = rng.choices([1, 2, 3, 4, 5, 6], [0.05, 0.3, 0.3, 0.3, 0.05, 0.0] if tight else [0.08, 0.17, 0.25, 0.3, 0.15, 0.05])[0]
        for a in rng.sample(range(na), k): E.add((a, g))
        if frozen and rng.random() < 0.25: E.add((rng.choice(frozen), g))
    for i in range(len(stones)):
        for j in range(i + 1, len(stones)):
            if col[stones[i]] == col[stones[j]] and rng.random() < 0.08: E.add((stones[i], stones[j]))
    mover = rng.randint(0, 1)
    flat = " ".join(f"{a} {b}" for a, b in sorted(E))
    print(f"E {len(col)} {mover} {''.join(col)} {len(E)} {flat}")
