"""R06 item 3: fixed partial-placement (sub-template) patches on the residual, ranks 5-7 (oracle diagnostic measurement, not a proof).

Universe : reachable 4x4 positions of rank 5, 6, 7 with |A| >= 9 (the residual), as D8 orbits weighted by orbit size.
Templates (each taken up to D8, the rank is part of the template):
  stones  : a set of s stones of the position, 2 <= s <= 6 (colours kept, nothing said about the other cells)
  window  : the full 3-valued content of an a x b rectangle, 3 <= area <= 12
A template is PURE if every residual position of that rank containing it has the same value (no counterexample).
Greedy cover: repeatedly take the pure template covering the most not-yet-covered positions.
Null model: the same computation after shuffling the values among the D8 orbits of each rank.
Output: data/r06_templates.json, data/r06_templates_pure7.pkl (pure rank-7 templates with supports, for r06_kernel.py)
"""
import heapq, json, pickle, random, sys, time
from collections import defaultdict
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import PERM, bits, pc, sq

IMG = [[0] * 65536 for _ in range(8)]
for g in range(8):
    t = IMG[g]; pg = PERM[g]
    for m in range(1, 65536):
        low = m & -m
        t[m] = t[m ^ low] | 1 << pg[low.bit_length() - 1]
SUBS = {}
def subsets(m):
    if m not in SUBS:
        bs = list(bits(m)); out = []
        for k in range(1 << len(bs)):
            s = 0
            for j, b in enumerate(bs):
                if k >> j & 1: s |= 1 << b
            out.append((pc(s), s))
        SUBS[m] = out
    return SUBS[m]
WINDOWS = []
for a in range(1, 5):
    for b in range(1, 5):
        if 3 <= a * b <= 12:
            for r0 in range(5 - a):
                for c0 in range(5 - b):
                    WINDOWS.append(sum(1 << ((r0 + i) * 4 + c0 + j) for i in range(a) for j in range(b)))
I0, I1, I2, I3, I4, I5, I6, I7 = IMG


def templates(bm, wm, rank):
    out = set()
    sb, sw = subsets(bm), subsets(wm)
    for kb, b in sb:
        for kw, w in sw:
            if 2 <= kb + kw <= 6:
                out.add((rank, 0, min(I0[b] << 16 | I0[w], I1[b] << 16 | I1[w], I2[b] << 16 | I2[w], I3[b] << 16 | I3[w],
                                      I4[b] << 16 | I4[w], I5[b] << 16 | I5[w], I6[b] << 16 | I6[w], I7[b] << 16 | I7[w])))
    for W in WINDOWS:
        b, w = bm & W, wm & W
        out.add((rank, 1, min(t[W] << 32 | t[b] << 16 | t[w] for t in IMG)))
    return out


def describe(t):
    rank, fam, code = t
    if fam == 0:
        b, w = code >> 16, code & 0xFFFF
        return f"rank {rank} stones B[{' '.join(sq(p) for p in bits(b))}] W[{' '.join(sq(p) for p in bits(w))}]"
    W, b, w = code >> 32, code >> 16 & 0xFFFF, code & 0xFFFF
    rows = "/".join("".join(("B" if b >> (r * 4 + c) & 1 else "W" if w >> (r * 4 + c) & 1 else ".") if W >> (r * 4 + c) & 1 else " "
                            for c in range(4)) for r in range(3, -1, -1))
    return f"rank {rank} window [{rows}]"


def size_of(t):
    return pc(t[2] >> 16) + pc(t[2] & 0xFFFF) if t[1] == 0 else pc(t[2] >> 32)


def greedy(pure, weight, marks=(1, 5, 20, 100, 500, 2000)):
    """pure: template -> list of orbit indices.  -> coverage (positions) after the first k greedy picks, and the picks."""
    covered = bytearray(len(weight)); heap = [(-sum(weight[i] for i in v), t) for t, v in pure.items()]
    heapq.heapify(heap); picks = []; tot = 0; cum = {}
    while heap and len(picks) < max(marks):
        g, t = heapq.heappop(heap)
        gain = sum(weight[i] for i in pure[t] if not covered[i])
        if gain == 0: continue
        if heap and -heap[0][0] > gain: heapq.heappush(heap, (-gain, t)); continue
        for i in pure[t]: covered[i] = 1
        tot += gain; picks.append((t, gain))
        if len(picks) in marks: cum[len(picks)] = tot
    cum["all_picks"] = (len(picks), tot)
    return cum, picks


def main():
    D = pickle.load(open("../data/r06_classes.pkl", "rb"))
    orb = [(bm, wm, rank, code == 1, osz) for bm, wm, rank, code, osz, n, mover, ki, el in D["reps"] if 5 <= rank <= 7 and n >= 9]
    weight = [o[4] for o in orb]
    rng = random.Random(6)
    shuf = [None] * len(orb)
    for r in (5, 6, 7):
        idx = [i for i, o in enumerate(orb) if o[2] == r]; vals = [orb[i][3] for i in idx]; rng.shuffle(vals)
        for i, v in zip(idx, vals): shuf[i] = v
    t0 = time.time()
    tot, win, win2 = defaultdict(int), defaultdict(int), defaultdict(int)
    for i, (bm, wm, rank, w, osz) in enumerate(orb):
        if i % 10000 == 0: print("pass1", i, round(time.time() - t0), "s", len(tot), flush=True)
        s2 = shuf[i]
        for t in templates(bm, wm, rank):
            tot[t] += 1
            if w: win[t] += 1
            if s2: win2[t] += 1
    pure = {t for t, k in tot.items() if win[t] in (0, k)}
    pure2 = {t for t, k in tot.items() if win2[t] in (0, k)}
    sup, sup2 = defaultdict(list), defaultdict(list)
    for i, (bm, wm, rank, w, osz) in enumerate(orb):
        if i % 10000 == 0: print("pass2", i, round(time.time() - t0), "s", flush=True)
        for t in templates(bm, wm, rank):
            if t in pure: sup[t].append(i)
            if t in pure2: sup2[t].append(i)
    res = dict(universe=dict(orbits=len(orb), positions=sum(weight),
                             by_rank={r: dict(orbits=sum(1 for o in orb if o[2] == r), positions=sum(o[4] for o in orb if o[2] == r),
                                              mover_win_share=round(sum(o[4] for o in orb if o[2] == r and o[3]) / sum(o[4] for o in orb if o[2] == r), 4)) for r in (5, 6, 7)}),
               templates_total=len(tot), pure_total=len(pure), pure_total_shuffled=len(pure2),
               pure_with_at_least_2_orbits=sum(1 for t in pure if tot[t] >= 2), pure_with_at_least_2_orbits_shuffled=sum(1 for t in pure2 if tot[t] >= 2))
    U = sum(weight)

    def block(name, sel, universe_rank=None):
        uw = U if universe_rank is None else sum(o[4] for o in orb if o[2] == universe_rank)
        out = {}
        for label, S in (("actual", sup), ("shuffled", sup2)):
            cand = {t: v for t, v in S.items() if sel(t) and len(v) >= 2}
            cum, picks = greedy(cand, weight)
            out[label] = dict(candidates=len(cand), universe_positions=uw,
                              greedy_cover_positions={str(k): v for k, v in cum.items() if k != "all_picks"},
                              greedy_cover_share={str(k): round(v / uw, 4) for k, v in cum.items() if k != "all_picks"},
                              greedy_cover_pct_1dp={str(k): round(100.0 * v / uw, 1) for k, v in cum.items() if k != "all_picks"},
                              picks_until_exhausted=cum["all_picks"][0], cover_when_exhausted=round(cum["all_picks"][1] / uw, 4),
                              largest_single=round(picks[0][1] / uw, 5) if picks else 0)
            if label == "actual":
                out["top10"] = [dict(template=describe(t), cells=size_of(t), gain_positions=g, orbits=len(S[t]),
                                     value="mover WIN" if orb[S[t][0]][3] else "mover LOSE") for t, g in picks[:10]]
        res[name] = out
        print(name, json.dumps({k: out[k]["greedy_cover_pct_1dp"] for k in ("actual", "shuffled")}), flush=True)

    block("all_ranks_5_7", lambda t: True)
    for r in (5, 6, 7):
        block(f"rank_{r}", lambda t, r=r: t[0] == r, r)
    block("stones_only_5_7", lambda t: t[1] == 0)
    block("windows_only_5_7", lambda t: t[1] == 1)
    for s in (2, 3, 4, 5, 6):
        block(f"stones_{s}_rank_7", lambda t, s=s: t[0] == 7 and t[1] == 0 and size_of(t) == s, 7)
    block("stones_le4_5_7", lambda t: t[1] == 0 and size_of(t) <= 4)
    small = lambda t: size_of(t) <= (5 if t[1] == 0 else 9)      # excludes "the position minus one stone" and near-full windows
    block("small_5_7", small)
    for r in (5, 6, 7):
        block(f"small_rank_{r}", lambda t, r=r: t[0] == r and small(t), r)
    block("windows_le6_5_7", lambda t: t[1] == 1 and size_of(t) <= 6)
    json.dump(res, open("../data/r06_templates.json", "w"), indent=1)
    idx7 = {(o[0], o[1]): i for i, o in enumerate(orb) if o[2] == 7}
    pickle.dump(dict(index=idx7, pure={t: v for t, v in sup.items() if t[0] == 7 and len(v) >= 2},
                     value={t: orb[v[0]][3] for t, v in sup.items() if t[0] == 7}, desc={}), open("../data/r06_templates_pure7.pkl", "wb"))
    print("done", round(time.time() - t0), "s")


if __name__ == "__main__":
    main()
