"""All rot180+colour-swap symmetric 4x4 positions (Black to move): where can the mirror reply fail?
(oracle diagnostic measurement, not a proof)
For each symmetric valid position S and each legal Black move q:
  - is White's mirror reply 15-q legal?  If not, why (capture of a Black group / suicide)?
  - value of S (Black to move) and value after q, mirror.
"""
import sys, itertools, json
from collections import Counter
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import NB, bits, pc, groups, legal_mask, sq
TBL = open("../data/values_3pow16.bin", "rb").read()
P3 = [3 ** p for p in range(16)]
idx = lambda bm, wm: sum(P3[p] for p in bits(bm)) + sum(2 * P3[p] for p in bits(wm))
rot = lambda m: sum(1 << (15 - p) for p in bits(m))
pairs = [(p, 15 - p) for p in range(8)]
st = Counter(); ex = []
vals = Counter()
for choice in itertools.product(range(3), repeat=8):
    bm = 0
    for (p, q), c in zip(pairs, choice):
        if c == 1: bm |= 1 << p
        elif c == 2: bm |= 1 << q
    wm = rot(bm)
    v = TBL[idx(bm, wm)]
    if v == 0: continue                      # invalid or unreachable
    vals[(pc(bm), v)] += 1
    E = ~(bm | wm) & 0xFFFF
    LB = legal_mask(groups(bm, E), groups(wm, E), E)
    for q in bits(LB):
        b2 = bm | 1 << q; m = 15 - q
        E2 = E & ~(1 << q)
        gB, gW = groups(b2, E2), groups(wm, E2)
        if legal_mask(gW, gB, E2) >> m & 1:
            st["mirror legal"] += 1
            continue
        # why illegal: capture (some Black group has lib == {m}) or suicide
        cap = any(lib == 1 << m for _, lib in gB)
        st["mirror illegal: capture" if cap else "mirror illegal: suicide"] += 1
        Gq = next(g for g, lib in gB if g >> q & 1)
        ex.append((pc(bm), sq(q), cap))
print("symmetric reachable positions by (stones per colour, value for Black to move):", dict(sorted(vals.items())))
print(dict(st))

# ---- mirror-atari (MA) characterisation --------------------------------------------------------------
# MA move: in a symmetric position S (Black to move), a legal Black q whose Black group after q has liberty set {15-q}.
# Lemma (hand-provable): after legal q, White's mirror 15-q is legal  <=>  q is not an MA move.
# Hence the mirror strategy (White always mirrors) beats every Black line from S  <=>  no Black line of legal moves,
# answered by mirroring, reaches a symmetric position with an MA move.  This is a ONE-player reachability problem.
from functools import lru_cache
def is_ma(bm, wm, q):
    E = ~(bm | wm) & 0xFFFF; b2 = bm | 1 << q
    for g, lib in groups(b2, E & ~(1 << q)):
        if g >> q & 1: return lib == 1 << (15 - q)
@lru_cache(None)
def mirror_wins(bm):          # symmetric position given by Black mask; White = rot(Black)
    wm = rot(bm); E = ~(bm | wm) & 0xFFFF
    LB = legal_mask(groups(bm, E), groups(wm, E), E)
    for q in bits(LB):
        if is_ma(bm, wm, q): return False
        if not mirror_wins(bm | 1 << q): return False
    return True
chk = Counter(); ma_cls = {}
from diag_lowrank import PERM
def canon(bm, wm, q):
    return min((sum(1 << PERM[g][p] for p in bits(bm)), sum(1 << PERM[g][p] for p in bits(wm)), PERM[g][q]) for g in range(8))
def show(bm, wm):
    return "/".join("".join("B" if bm >> (r * 4 + c) & 1 else "W" if wm >> (r * 4 + c) & 1 else "." for c in range(4)) for r in range(3, -1, -1))
for choice in itertools.product(range(3), repeat=8):
    bm = 0
    for (p, q), c in zip(pairs, choice):
        if c == 1: bm |= 1 << p
        elif c == 2: bm |= 1 << q
    wm = rot(bm); v = TBL[idx(bm, wm)]
    if v == 0: continue
    mw = mirror_wins(bm)
    chk[("value", "Black WIN" if v == 1 else "Black LOSE", "mirror wins" if mw else "mirror fails")] += 1
    E = ~(bm | wm) & 0xFFFF
    for q in bits(legal_mask(groups(bm, E), groups(wm, E), E)):
        if is_ma(bm, wm, q):
            k = canon(bm, wm, q)
            ma_cls.setdefault(k, (pc(bm), show(bm, wm), sq(q), sq(15 - q)))
print("symmetric positions: value vs mirror-strategy outcome:", dict(chk))
print("root (empty board): mirror strategy wins?", mirror_wins(0))
byk = Counter(v[0] for v in ma_cls.values())
print("MA classes (D8):", len(ma_cls), "by stones per colour before the MA move:", dict(sorted(byk.items())))
for k, v in sorted(ma_cls.items(), key=lambda kv: kv[1][0])[:12]:
    print("  ", v)
# shortest Black line from the empty board to an MA move under mirroring
from collections import deque
dq = deque([(0, ())]); seen = {0}; found = None
while dq:
    bm, line = dq.popleft(); wm = rot(bm); E = ~(bm | wm) & 0xFFFF
    for q in bits(legal_mask(groups(bm, E), groups(wm, E), E)):
        if is_ma(bm, wm, q): found = line + (sq(q),); break
        nb = bm | 1 << q
        if nb not in seen: seen.add(nb); dq.append((nb, line + (sq(q),)))
    if found: break
print("shortest mirror-breaking Black line from the empty board (Black moves; White mirrors):", found)
