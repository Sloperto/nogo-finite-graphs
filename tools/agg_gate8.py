"""Aggregate gate8.exe output (oracle diagnostic measurement, not a proof).
Usage: python agg_gate8.py gate8_4x4.out gate8_general.out > ../data/gate8_summary.json
The realisation column of gate8 is  >0 the value of the realised position,  0 realisation not run,
-1 too many vertices for the gadget graph (skipped),  -2 the gadget position is invalid,
-3 the gadget position has the wrong frozen or active set.  The codes are counted separately; the
exit status is 1 if any -2 or -3 occurs, or if an input file has no instance.
"""
import sys, json
from collections import Counter, defaultdict

def parse(path):
    for line in open(path):
        f = line.split()
        if not f or f[0] == "X": continue
        r = dict(kind=f[0], n=int(f[1]), beta=int(f[2]), tnz=int(f[3]), maxf=int(f[4]), nf4=int(f[5]),
                 w=int(f[6]), rank=int(f[7]), vabs=int(f[8]), truth=int(f[9]), dtw=int(f[10]), real=int(f[11]))
        k = [int(x) for x in f[12:24]]
        (r["tl"], r["tlm"], r["tlm_tb"], r["tlm_b3"], r["last"], r["ts2"], r["ts2m"], r["ts3"], r["ts3m"],
         r["ts3m_tb"], r["ts3m_b3"], r["ts3deg"]) = k
        L = [int(x) for x in f[24:]]
        r["layers"] = [L[3 * d:3 * d + 3] for d in range(r["n"] + 1)]
        yield r

def summarise(path, grid):
    S = Counter(); dtw = defaultdict(Counter); lay = defaultdict(lambda: defaultdict(lambda: [0, 0, 0]))
    cov = Counter()
    inst_bad = Counter()
    for r in parse(path):
        S["instances"] += 1; S["weight"] += r["w"]
        S["value_mismatch"] += r["vabs"] != r["truth"]
        if r["real"] > 0: S["realised"] += 1; S["realise_mismatch"] += r["real"] != r["vabs"]
        elif r["real"] == 0: S["realise_not_run"] += 1
        elif r["real"] == -1: S["realise_skipped_too_many_vertices"] += 1
        elif r["real"] == -2: S["realise_invalid_gadget_position"] += 1
        elif r["real"] == -3: S["realise_wrong_frozen_or_active_set"] += 1
        else: S["realise_unknown_code"] += 1
        for k in ("tl", "tlm", "tlm_tb", "tlm_b3", "last", "ts2", "ts2m", "ts3", "ts3m", "ts3m_tb", "ts3m_b3", "ts3deg"):
            S[k] += r[k]
        inst_bad["TL T-blind wrong somewhere"] += r["tlm_tb"] > 0
        inst_bad["TL blocker<=3 wrong somewhere"] += r["tlm_b3"] > 0
        inst_bad["TS T-blind wrong somewhere"] += r["ts3m_tb"] > 0
        inst_bad["TS blocker<=3 wrong somewhere"] += r["ts3m_b3"] > 0
        inst_bad["has T nonempty"] += r["tnz"] > 0
        inst_bad["has false record of size>=4"] += r["nf4"] > 0
        inst_bad["last vacancy ever legal (8th-move type)"] += r["last"] > 0
        key = f"n={r['n']}" + ("" if grid else f",T{'+' if r['tnz'] else '0'}")
        dtw[key][r["dtw"]] += r["w"]
        for d, (st, ki, de) in enumerate(r["layers"]):
            a = lay[key][d]; a[0] += st; a[1] += ki; a[2] += de
        if grid and r["rank"] <= 8 and r["n"] <= 8:
            cov["rank<=8 states with |A|<=8"] += r["w"]
            if r["n"] <= 6 or (r["n"] == 7 and not r["tnz"]): cov["A3 (|A|<=6, or 7 with T empty)"] += r["w"]
            elif r["n"] == 7: cov["|A|=7, T nonempty (new for NoGo8+)"] += r["w"]
            else: cov["|A|=8 (new for NoGo8+)"] += r["w"]
            cov[f"by rank {r['rank']}: A3" if (r["n"] <= 6 or (r["n"] == 7 and not r["tnz"])) else f"by rank {r['rank']}: rest"] += r["w"]
    out = {"totals": dict(S), "instance_flags": dict(inst_bad),
           "dtw_by_n (weighted)": {k: dict(sorted(v.items())) for k, v in sorted(dtw.items())},
           "layers_by_n (stuck, kill, deep) summed over instances": {k: {d: v for d, v in sorted(L.items())} for k, L in sorted(lay.items())}}
    if grid: out["coverage_rank_le8"] = dict(cov)
    return out

res = {"4x4": summarise(sys.argv[1], True), "general": summarise(sys.argv[2], False)}
print(json.dumps(res, indent=1))
bad = []
for part, out in res.items():
    T = out["totals"]
    if not T.get("instances"): bad.append("%s: no instance" % part)
    for k in ("realise_invalid_gadget_position", "realise_wrong_frozen_or_active_set", "realise_unknown_code"):
        if T.get(k): bad.append("%s: %s = %d" % (part, k, T[k]))
if bad:
    print("FAIL: " + "; ".join(bad), file=sys.stderr); sys.exit(1)
