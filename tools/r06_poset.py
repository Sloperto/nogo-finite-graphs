"""R06 item 1: blocker monotonicity (T8 candidate) — natural comparable pairs on 4x4, partial-order compression of the
residual (rank <= 7, |A| >= 9), and lowering F_winner to the empty family (oracle diagnostic measurement, not a proof).

Order (Black's point of view) inside one key class:  e1 <= e2  iff  F_B(e1) ⊆ F_B(e2) and F_W(e1) ⊇ F_W(e2)
(up to an automorphism of the key).  T8 candidate: Black wins e1  =>  Black wins e2.
Input : data/r06_classes.pkl (r06_classes.py), data/r06_solve_4x4.out (r06solve.exe K < g4x4.txt)
Output: data/r06_poset.json, data/r06_poset_order.pkl (per-key order relation of the residual, used by r06_kernel.py)
"""
import json, pickle, sys
from collections import defaultdict, Counter
from r06_common import relabel

D = pickle.load(open("../data/r06_classes.pkl", "rb"))
reps, keys = D["reps"], D["keys"]
low = {}
for line in open("../data/r06_solve_4x4.out"):
    t = line.split()
    if not t: continue
    if t[0] != "G" or len(t) != 9:
        sys.exit("error: unexpected line in r06_solve_4x4.out: " + line.strip()[:80])
    if (int(t[1]), int(t[2])) in low:
        sys.exit("error: duplicate solver key (bm=%s, wm=%s) in r06_solve_4x4.out" % (t[1], t[2]))
    low[(int(t[1]), int(t[2]))] = tuple(int(x) for x in t[3:9])       # n vabs vB0 vW0 viol changed
if not low:
    sys.exit("error: r06_solve_4x4.out is empty")

res = {}
# ---- classes
cls = defaultdict(dict)        # key -> element -> [black wins, positions, orbits, residual positions, residual orbits]
conflicts = skipped = 0
for bm, wm, rank, code, osz, n, mover, ki, el in reps:
    if ki < 0: skipped += 1; continue
    bw = (mover == 0) == (code == 1)
    e = cls[ki].setdefault(el, [bw, 0, 0, 0, 0, rank])
    if e[0] != bw: conflicts += 1
    e[1] += osz; e[2] += 1
    if rank <= 7 and n >= 9: e[3] += osz; e[4] += 1
res["all_ranks"] = dict(orbits=len(reps), key_classes=len(cls), elements=sum(len(v) for v in cls.values()),
                        value_conflicts_inside_an_element=conflicts, too_symmetric_skipped=skipped)


def order(ki, els):
    """list of (i, j) with els[i] < els[j] strictly (Black order), up to automorphisms of the key."""
    auts = keys[ki][1]
    fb = [frozenset(e[0]) for e in els]; fw = [frozenset(e[1]) for e in els]
    if len(auts) == 1:
        imgs = [[(fb[i], fw[i])] for i in range(len(els))]
    else:
        imgs = [list({(frozenset(relabel(R, q) for R in e[0]), frozenset(relabel(R, q) for R in e[1])) for q in auts}) for e in els]
    out = []
    for i in range(len(els)):
        for j in range(len(els)):
            if i == j or len(fb[i]) > len(fb[j]) or len(fw[i]) < len(fw[j]): continue
            if any(a <= fb[j] and b >= fw[j] for a, b in imgs[i]): out.append((i, j))
    return out


# ---- natural comparable pairs, all ranks; antichain on the residual
viol = pairs = pairs_res = 0
size_hist = Counter()
R = dict(key_classes=0, elements=0, orbits=0, positions=0, singleton_key_classes=0, elements_in_singleton_classes=0,
         comparable_pairs=0, black_win_elements=0, black_loss_elements=0,
         minimal_black_win=0, maximal_black_loss=0, covered_elements=0, covered_positions=0, covered_orbits=0)
order_res = {}
big = []
BR = defaultdict(lambda: [0, 0, 0, 0])      # rank -> [elements, covered elements, positions, covered positions]
for ki, d in cls.items():
    els = list(d)
    isres = any(d[e][3] for e in els)
    if isres:
        assert all(d[e][3] for e in els)
        R["key_classes"] += 1; R["elements"] += len(els)
        R["orbits"] += sum(d[e][4] for e in els); R["positions"] += sum(d[e][3] for e in els)
        size_hist[min(len(els), 50) if len(els) < 50 else 50] += 1
        if len(els) == 1: R["singleton_key_classes"] += 1; R["elements_in_singleton_classes"] += 1
    if len(els) == 1:
        if isres:
            R["black_win_elements" if d[els[0]][0] else "black_loss_elements"] += 1; R["minimal_black_win" if d[els[0]][0] else "maximal_black_loss"] += 1
            BR[d[els[0]][5]][0] += 1; BR[d[els[0]][5]][2] += d[els[0]][3]
        continue
    if len(els) > 3000: big.append((ki, len(els)))
    rel = order(ki, els)
    pairs += len(rel)
    for i, j in rel:
        if d[els[i]][0] and not d[els[j]][0]: viol += 1
    if isres:
        pairs_res += len(rel)
        order_res[ki] = (els, rel)
        below = defaultdict(list); above = defaultdict(list)
        for i, j in rel: above[i].append(j); below[j].append(i)
        for i, e in enumerate(els):
            bw = d[e][0]
            R["black_win_elements" if bw else "black_loss_elements"] += 1
            cov = any(d[els[j]][0] for j in below[i]) if bw else any(not d[els[j]][0] for j in above[i])
            BR[d[e][5]][0] += 1; BR[d[e][5]][2] += d[e][3]
            if cov: BR[d[e][5]][1] += 1; BR[d[e][5]][3] += d[e][3]
            if cov:
                R["covered_elements"] += 1; R["covered_positions"] += d[e][3]; R["covered_orbits"] += d[e][4]
            else:
                R["minimal_black_win" if bw else "maximal_black_loss"] += 1
R["comparable_pairs"] = pairs_res
R["by_rank"] = {r: dict(elements=v[0], covered_elements=v[1], positions=v[2], covered_positions=v[3]) for r, v in sorted(BR.items())}
R["antichain_total"] = R["minimal_black_win"] + R["maximal_black_loss"]
R["key_class_size_histogram(50=50+)"] = dict(sorted(size_hist.items()))
res["natural_pairs_all_ranks"] = dict(comparable_pairs=pairs, monotonicity_violations=viol, largest_classes=sorted(big, key=lambda x: -x[1])[:5])
res["residual_poset"] = R

# ---- prediction by the key alone (S_B, S_W, T_B, T_W, mover): majority outcome of each key class on the residual
KO = defaultdict(lambda: [0, 0])          # key -> [Black-win positions, Black-loss positions]
for ki, d in cls.items():
    for e, v in d.items():
        if v[3]: KO[ki][0 if v[0] else 1] += v[3]
ko_pos = sum(a + b for a, b in KO.values()); ko_min = sum(min(a, b) for a, b in KO.values())
res["key_only_prediction_residual"] = dict(
    key_classes=len(KO), mixed_key_classes=sum(1 for a, b in KO.values() if a and b), positions=ko_pos,
    minority_positions=ko_min, majority_positions=ko_pos - ko_min, majority_share=round((ko_pos - ko_min) / ko_pos, 4),
    residual_positions_without_key=sum(osz for bm, wm, rank, code, osz, n, mover, ki, el in reps
                                       if ki < 0 and rank <= 7 and n >= 9))
pickle.dump(dict(order=order_res), open("../data/r06_poset_order.pkl", "wb"))

# ---- lowering the winner's blockers to the empty family (S fixed)
L = defaultdict(lambda: [0, 0, 0, 0])      # rank -> [positions, preserved positions, orbits, preserved orbits]
LB = [0, 0]; LW = [0, 0]
abs_mismatch = 0
red_before, red_after, red_key = set(), set(), set()
for bm, wm, rank, code, osz, n, mover, ki, el in reps:
    lw = low.get((bm, wm))
    if lw is None:
        sys.exit("error: orbit (bm=%d, wm=%d) of r06_classes.pkl has no line in r06_solve_4x4.out" % (bm, wm))
    code = 1 if code == 1 else 2                      # orbit dump: 1 WIN, anything else LOSE (as in mk4x4.py)
    if lw[1] != code: abs_mismatch += 1
    if not (rank <= 7 and n >= 9): continue
    bw = (mover == 0) == (code == 1)
    pres = (lw[2] == code) if bw else (lw[3] == code)
    L[rank][0] += osz; L[rank][2] += 1
    side = LB if bw else LW
    side[0] += osz
    if pres:
        L[rank][1] += osz; L[rank][3] += 1; side[1] += osz
        if ki >= 0:
            auts = keys[ki][1]
            loser = el[1] if bw else el[0]
            red_before.add((ki, el))
            red_after.add((ki, bw, min(tuple(sorted(relabel(Rr, q) for Rr in loser)) for q in auts)))
            red_key.add((ki, bw))
tp = sum(v[0] for v in L.values()); pp = sum(v[1] for v in L.values())
res["lowering_winner_blockers_to_empty"] = dict(
    abstract_value_vs_oracle_mismatch_all_ranks=abs_mismatch, solver_lines=len(low),
    residual_positions=tp, preserved_positions=pp, preserved_share=round(pp / tp, 4),
    black_win_positions=LB[0], black_win_preserved=LB[1], black_loss_positions=LW[0], black_loss_preserved=LW[1],
    by_rank={r: dict(positions=v[0], preserved=v[1], share=round(v[1] / v[0], 4), orbits=v[2], preserved_orbits=v[3]) for r, v in sorted(L.items())},
    preserved_elements=len(red_before), reduced_classes_key_plus_loser_blockers=len(red_after), reduced_classes_key_only=len(red_key))
json.dump(res, open("../data/r06_poset.json", "w"), indent=1)
print(json.dumps(res, indent=1))
