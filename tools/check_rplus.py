"""Oracle check for theorem T2 (monotonicity of permanent illegality + R+ reduction) over ALL reachable 4x4 ranks.
Oracle diagnostic measurement, not a proof.

For every D8 orbit representative (data/orbits_all.bin) it checks, exactly (labelled, no isomorphism):
  (M)  monotonicity: for every legal move, L_X(child) is a subset of L_X(parent) for both colours X
  (L)  legality formula: legal set predicted from the R+ datum == actual legal set, both colours
  (U)  update rule: R+(child) predicted from (R+(parent), move) == R+(child) computed directly
and, up to isomorphism (canonical labelling), that each R+ class has a single value (V).
"""
import json, struct, sys, time
from collections import defaultdict, Counter
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import NB, bits, pc, decode, groups, legal_mask, struct_key


def datum(bm, wm):
    """R+ datum of a valid position (labelled by board points). Returns dict."""
    E = ~(bm | wm) & 0xFFFF
    gB, gW = groups(bm, E), groups(wm, E)
    LB, LW = legal_mask(gB, gW, E), legal_mask(gW, gB, E)
    A = LB | LW
    Z = E & ~A
    fadj = 0
    for u in bits(A):
        if NB[u] & Z:
            fadj |= 1 << u
    fal, T = [set(), set()], [fadj, fadj]
    for X, gs in ((0, gB), (1, gW)):
        for _, lib in gs:
            if lib & Z:
                T[X] |= lib & A
            else:
                fal[X].add(lib)
    return {"A": A, "fal": [frozenset(fal[0]), frozenset(fal[1])], "T": T, "LB": LB, "LW": LW,
            "turn": 0 if pc(bm) == pc(wm) else 1}


def legal_from(d, X, v):
    """legality of colour X at v (v in A) from the datum only (Step 1)."""
    Y = 1 - X
    if (1 << v) in d["fal"][Y]:
        return False
    if d["T"][X] >> v & 1:
        return True
    if NB[v] & d["A"]:
        return True
    return any((S >> v & 1) and S != (1 << v) for S in d["fal"][X])


def predict_child(d, X, v):
    """R+ of the child from (datum, move) only: Step 2 (pre-datum w.r.t. old frozen set) + normalisation."""
    Y = 1 - X
    bv = 1 << v
    A = d["A"] & ~bv
    fal = [set(), set()]
    T = [d["T"][0] & ~bv, d["T"][1] & ~bv]
    fal[Y] = {S & ~bv for S in d["fal"][Y]}
    fal[X] = {S for S in d["fal"][X] if not S & bv}
    merged = NB[v] & d["A"]
    for S in d["fal"][X]:
        if S & bv:
            merged |= S
    merged &= ~bv
    if d["T"][X] >> v & 1:
        T[X] |= merged
    else:
        fal[X].add(merged)
    pre = {"A": A, "fal": fal, "T": T}
    # normalisation: newly frozen points N (illegal for both, computed from the pre-datum)
    Nw = 0
    for u in bits(A):
        if not legal_from(pre, 0, u) and not legal_from(pre, 1, u):
            Nw |= 1 << u
    A2 = A & ~Nw
    fal2, T2 = [set(), set()], [0, 0]
    for Xc in (0, 1):
        T2[Xc] = T[Xc] & ~Nw
        for S in fal[Xc]:
            if S & Nw:
                T2[Xc] |= S & ~Nw
            else:
                fal2[Xc].add(S)
    for u in bits(A2):
        if NB[u] & Nw:
            T2[0] |= 1 << u; T2[1] |= 1 << u
    return {"A": A2, "fal": [frozenset(fal2[0]), frozenset(fal2[1])], "T": T2}


def key_of(d):
    A = d["A"]
    adjA = {p: NB[p] & A for p in bits(A)}
    recs = [(("F", X), frozenset(bits(S))) for X in (0, 1) for S in d["fal"][X]]
    lab = lambda p: (bool(d["T"][0] >> p & 1), bool(d["T"][1] >> p & 1))
    return struct_key(A, adjA, lab, recs, d["turn"])


def main():
    raw = open(sys.argv[1] if len(sys.argv) > 1 else "../data/orbits_all.bin", "rb").read()
    recs = [struct.unpack_from("<iBBBB", raw, k) for k in range(0, len(raw), 8)]
    bad = Counter()
    examples = defaultdict(list)
    classes = defaultdict(set)
    cls_rank = defaultdict(set)
    edges = 0
    t0 = time.time()
    for n, (i, rank, code, osz, _) in enumerate(recs):
        if n % 50000 == 0:
            print(n, round(time.time() - t0), "s", flush=True)
        bm, wm = decode(i)
        d = datum(bm, wm)
        X = d["turn"]
        for C, Lc in ((0, d["LB"]), (1, d["LW"])):
            pred = 0
            for v in bits(d["A"]):
                if legal_from(d, C, v):
                    pred |= 1 << v
            if pred != Lc:
                bad["L"] += 1; examples["L"].append(i)
        Lm = d["LB"] if X == 0 else d["LW"]
        for v in bits(Lm):
            edges += 1
            cb, cw = (bm | 1 << v, wm) if X == 0 else (bm, wm | 1 << v)
            dc = datum(cb, cw)
            if (dc["LB"] & ~d["LB"]) or (dc["LW"] & ~d["LW"]):
                bad["M"] += 1; examples["M"].append((i, v))
            pc_ = predict_child(d, X, v)
            if pc_["A"] != dc["A"] or pc_["fal"] != dc["fal"] or pc_["T"] != dc["T"]:
                bad["U"] += 1; examples["U"].append((i, v))
        k = key_of(d)
        classes[k].add(code == 1)
        cls_rank[k].add(rank)
    conflicts = sum(1 for s in classes.values() if len(s) > 1)
    res = {
        "orbits_checked": len(recs),
        "legal_edges_checked_on_representatives": edges,
        "monotonicity_failures": bad["M"],
        "legality_formula_failures": bad["L"],
        "update_rule_failures": bad["U"],
        "Rplus_classes_all_ranks": len(classes),
        "Rplus_value_conflicts": conflicts,
        "Rplus_classes_spanning_several_ranks": sum(1 for s in cls_rank.values() if len(s) > 1),
        "examples": {k: v[:5] for k, v in examples.items()},
        "seconds": round(time.time() - t0, 1),
    }
    json.dump(res, open(sys.argv[2] if len(sys.argv) > 2 else "../data/check_rplus.json", "w"), indent=1)
    print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
