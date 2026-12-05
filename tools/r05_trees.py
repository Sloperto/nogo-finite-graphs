"""R05-1b: how well do shallow decision trees on static features separate rank-8 values? (oracle diagnostic measurement)
Weights = orbit sizes (states).  'pure leaf' = leaf with zero counterexamples over ALL rank-8 states.
Also: the feature-cell ceiling (positions grouped by identical feature vector) = best possible for ANY rule on these features.
"""
import json
import numpy as np
from collections import defaultdict
from sklearn.tree import DecisionTreeClassifier
from sklearn.model_selection import StratifiedKFold

D = np.load("../data/r05_rank8_features.npz")
X, y, w, names = D["X"], D["y"], D["w"], list(D["names"])
W = w.sum()
out = {"orbits": int(len(y)), "states": int(W), "black_win_share": float((w * y).sum() / W)}

# ceiling: identical feature vectors
cell = defaultdict(lambda: [0, 0])
for xi, yi, wi in zip(map(bytes, X), y, w): cell[xi][yi] += wi
pure = sum(a + b for a, b in cell.values() if a == 0 or b == 0)
best = sum(max(a, b) for a, b in cell.values())
out["feature_cells"] = len(cell)
out["ceiling_pure_cell_coverage"] = pure / W
out["ceiling_accuracy"] = best / W
print(f"feature cells {len(cell)}; pure-cell coverage ceiling {pure / W:.3%}; accuracy ceiling {best / W:.3%}")

def leaf_stats(t):
    leaf = t.apply(X)
    st = defaultdict(lambda: [0, 0])
    for l, yi, wi in zip(leaf, y, w): st[l][yi] += wi
    pl = [(a + b) for a, b in st.values() if a == 0 or b == 0]
    return len(st), sum(pl) / W, (max(pl) / W if pl else 0.0), sum(p for p in pl if p >= 0.01 * W) / W, \
        sum(1 for p in pl if p >= 0.01 * W)

res = []
skf = StratifiedKFold(5, shuffle=True, random_state=0)
for depth in (3, 4, 5, 6, 8, 10, 12, 16, None):
    t = DecisionTreeClassifier(max_depth=depth, random_state=0).fit(X, y, sample_weight=w)
    acc = float((t.predict(X) == y) @ w / W)
    cv = []
    for tr, te in skf.split(X, y):
        tt = DecisionTreeClassifier(max_depth=depth, random_state=0).fit(X[tr], y[tr], sample_weight=w[tr])
        cv.append(float((tt.predict(X[te]) == y[te]) @ w[te] / w[te].sum()))
    nl, pcov, pmax, pbig, nbig = leaf_stats(t)
    r = dict(depth=depth, train_acc=acc, cv_acc=float(np.mean(cv)), leaves=nl, pure_leaf_coverage=pcov,
             largest_pure_leaf=pmax, pure_leaves_ge1pct=nbig, coverage_of_pure_leaves_ge1pct=pbig)
    res.append(r)
    print(r)
out["trees"] = res

# rules of the pure leaves >= 1% in the depth-5 tree
t = DecisionTreeClassifier(max_depth=5, random_state=0).fit(X, y, sample_weight=w)
tr = t.tree_
leaf = t.apply(X)
st = defaultdict(lambda: [0, 0])
for l, yi, wi in zip(leaf, y, w): st[l][yi] += wi
paths = {}
def walk(nd, conds):
    if tr.children_left[nd] < 0:
        paths[nd] = conds; return
    f, th = names[tr.feature[nd]], tr.threshold[nd]
    walk(tr.children_left[nd], conds + [f"{f} <= {th:.1f}"])
    walk(tr.children_right[nd], conds + [f"{f} > {th:.1f}"])
walk(0, [])
rules = []
for l, (a, b) in st.items():
    if (a == 0 or b == 0) and a + b >= 0.005 * W:
        rules.append({"value": "Black WIN" if a == 0 else "Black LOSE", "share": (a + b) / W, "rule": paths[l]})
rules.sort(key=lambda r: -r["share"])
out["depth5_pure_rules_ge0.5pct"] = rules
for r in rules: print(f"  {r['share']:.2%} {r['value']}: " + " AND ".join(r["rule"]))
imp = sorted(zip(names, t.feature_importances_), key=lambda kv: -kv[1])[:10]
out["depth5_top_features"] = [(n, float(v)) for n, v in imp]
print("top features (depth 5):", out["depth5_top_features"])
json.dump(out, open("../data/r05_trees.json", "w"), indent=1)
