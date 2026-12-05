"""R06 item 3b: how far blocker monotonicity (T8 candidate) or pure sub-templates shrink the rank-7 White decisions
of the R05 weak-solution kernel (ADOPTED horizon, mirror + re-pairing; 741 D8 positions at rank 7)
(oracle diagnostic measurement, not a proof).
Inputs: r06_kernel_nodes.json, r06_classes.pkl, r06_poset_order.pkl, r06_solve_4x4.out, r06_templates_pure7.pkl
Output: data/r06_kernel.json
"""
import json, pickle
from collections import defaultdict, Counter
from r06_common import relabel

D = pickle.load(open("../data/r06_classes.pkl", "rb"))
reps, keys = D["reps"], D["keys"]
byid = {(r[0], r[1]): r for r in reps}
order = pickle.load(open("../data/r06_poset_order.pkl", "rb"))["order"]
low = {}
for line in open("../data/r06_solve_4x4.out"):
    t = line.split(); low[(int(t[1]), int(t[2]))] = tuple(int(x) for x in t[3:9])
TP = pickle.load(open("../data/r06_templates_pure7.pkl", "rb"))
bwin = {}
for bm, wm, rank, code, osz, n, mover, ki, el in reps:
    if ki >= 0: bwin[(ki, el)] = (mover == 0) == (code == 1)


def cover(universe, sets):
    """greedy set cover; sets: name -> set of universe items. -> (number of sets used, uncovered items)"""
    left = set(universe); used = 0
    sets = {k: v & left for k, v in sets.items()}
    while left:
        k = max(sets, key=lambda k: len(sets[k] & left), default=None)
        if k is None or len(sets[k] & left) < 2: break          # a set covering one node saves nothing
        left -= sets[k]; used += 1
    return used, len(left)


out = {}
K = json.load(open("../data/r06_kernel_nodes.json"))
for h in ("ADOPTED", "H8"):
    nodes = [tuple(x) for x in K[h]["nodes"] if x[2] == 7]
    r = dict(rank7_positions=len(nodes))
    ent = [byid[(b, w)] for b, w, _, _ in nodes]
    assert all(e[3] == 1 for e in ent)                              # White to move, White wins
    r["by_active_points"] = dict(sorted(Counter(e[5] for e in ent).items()))
    n9 = [e for e in ent if e[5] >= 9]
    r["rank7_positions_with_A_ge_9"] = len(n9)
    els = {(e[7], e[8]) for e in n9}
    r["distinct_elements(key, F_B, F_W)"] = len(els)
    r["distinct_key_classes"] = len({k for k, _ in els})
    # --- T8 among kernel nodes, and with any residual White-win (= Black-loss) element as dominator
    undominated = 0; dom_sets = defaultdict(set)
    for ki, el in els:
        if ki not in order:
            undominated += 1; dom_sets[(ki, el)].add((ki, el)); continue
        L, rel = order[ki]; pos = {e: i for i, e in enumerate(L)}; i = pos[el]
        ups = [L[j] for a, j in rel if a == i and not bwin[(ki, L[j])]]        # White-win elements above (Black order)
        if not any((ki, u) in els for u in ups): undominated += 1
        dom_sets[(ki, el)].add((ki, el))
        for u in ups: dom_sets[(ki, u)].add((ki, el))
    r["T8_among_kernel_nodes_undominated"] = undominated
    used, left = cover(els, dom_sets)
    r["T8_any_residual_dominator"] = dict(dominators_covering_2plus=used, left_single=left, independent=used + left)
    # --- lowering F_W to the empty family (White = mover = winner)
    pres = [e for e in n9 if low[(e[0], e[1])][3] == 1]
    red = set()
    for e in pres:
        auts = keys[e[7]][1]
        red.add((e[7], min(tuple(sorted(relabel(R, q) for R in e[8][0])) for q in auts)))
    pres_el = {(e[7], e[8]) for e in pres}
    r["lowering_F_W_to_empty"] = dict(positions_value_preserved=len(pres), elements_preserved=len(pres_el),
                                      reduced_classes=len(red), independent=len(red) + len(els) - len(pres_el))
    # --- pure sub-templates (mover WIN at rank 7, supported by >= 2 residual orbits)
    idx = TP["index"]; kn = {idx[(e[0], e[1])] for e in n9}
    def tcover(sel):
        sets = {t: set(v) & kn for t, v in TP["pure"].items() if TP["value"][t] and sel(t)}
        sets = {t: v for t, v in sets.items() if v}
        anyc = set().union(*sets.values()) if sets else set()
        used, left = cover(kn, sets)
        return dict(templates_touching_kernel=len(sets), kernel_nodes_in_some_pure_template=len(anyc),
                    templates_covering_2plus=used, left_single=left, independent=used + left)
    sz = lambda t: bin(t[2] >> 16).count("1") + bin(t[2] & 0xFFFF).count("1") if t[1] == 0 else bin(t[2] >> 32).count("1")
    r["templates_all"] = tcover(lambda t: True)
    r["templates_stones_le_5"] = tcover(lambda t: t[1] == 0 and sz(t) <= 5)
    r["templates_stones_le_4"] = tcover(lambda t: t[1] == 0 and sz(t) <= 4)
    r["templates_stones_6_only"] = tcover(lambda t: t[1] == 0 and sz(t) == 6)
    r["templates_windows"] = tcover(lambda t: t[1] == 1)
    r["templates_windows_le_9"] = tcover(lambda t: t[1] == 1 and sz(t) <= 9)
    r["templates_windows_le_6"] = tcover(lambda t: t[1] == 1 and sz(t) <= 6)
    r["templates_small(stones<=5, windows<=9)"] = tcover(lambda t: sz(t) <= (5 if t[1] == 0 else 9))
    out[h] = r
json.dump(out, open("../data/r06_kernel.json", "w"), indent=1)
print(json.dumps(out, indent=1))
