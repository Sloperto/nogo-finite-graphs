"""Probe (oracle diagnostic, not a proof): positions invariant under 180-degree rotation + colour swap.
If Black is to move in such a position, does Black always LOSE (White mirror strategy)?"""
import itertools, sys
sys.path.insert(0, __file__.rsplit("\\", 1)[0].rsplit("/", 1)[0])
from diag_lowrank import groups, legal_mask, pc, bits, NB
T = open(sys.argv[1] if len(sys.argv) > 1 else "../data/values_3pow16.bin", "rb").read()
P3 = [3 ** p for p in range(16)]
sig = lambda p: 15 - p  # 180-degree rotation
pairs = [(p, sig(p)) for p in range(8)]
from collections import Counter
res = Counter()
fail_examples = []
for ass in itertools.product((0, 1, 2), repeat=8):
    bm = wm = 0
    for (p, q), a in zip(pairs, ass):
        if a == 1: bm |= 1 << p; wm |= 1 << q
        elif a == 2: wm |= 1 << p; bm |= 1 << q
    i = sum(P3[p] for p in bits(bm)) + sum(2 * P3[p] for p in bits(wm))
    v = T[i]
    if v == 0:
        continue
    rank = pc(bm | wm)
    res[(rank, "WIN" if v == 1 else "LOSE")] += 1
    if v == 1 and len(fail_examples) < 5:
        fail_examples.append(i)
for k in sorted(res): print(k, res[k])
print("Black-to-move symmetric positions that are Black WIN (mirror fails):", sum(c for (r, v), c in res.items() if v == "WIN"))

# Mirror play from the empty board: does White's 180-degree reply ever become illegal?
seen, fails, maxdepth = set(), [], 0
def dfs(bm, wm, hist):
    global maxdepth
    key = (bm, wm)
    if key in seen: return
    seen.add(key)
    maxdepth = max(maxdepth, len(hist))
    E = ~(bm | wm) & 0xFFFF
    gB, gW = groups(bm, E), groups(wm, E)
    for p in bits(legal_mask(gB, gW, E)):
        b2 = bm | 1 << p; E2 = E & ~(1 << p); q = 15 - p
        ok = (E2 >> q & 1) and (legal_mask(groups(wm, E2), groups(b2, E2), E2) >> q & 1)
        name = lambda s: "abcd"[s % 4] + str(s // 4 + 1)
        if not ok:
            fails.append(hist + ["B" + name(p), "(W" + name(q) + " illegal)"])
            continue
        dfs(b2, wm | 1 << q, hist + ["B" + name(p), "W" + name(q)])
dfs(0, 0, [])
print("mirror-play symmetric positions visited:", len(seen), "max plies", maxdepth)
print("mirror failures:", len(fails))
for f in fails[:5]: print("  ", " ".join(f))

# Values of mirror-play positions (Black to move, symmetric), by rank
vr = Counter()
for bm, wm in seen:
    i = sum(P3[p] for p in bits(bm)) + sum(2 * P3[p] for p in bits(wm))
    vr[(pc(bm | wm), "WIN" if T[i] == 1 else "LOSE")] += 1
print("mirror-play reachable symmetric positions by (rank, Black value):", dict(sorted(vr.items())))
