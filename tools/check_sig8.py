"""Signature sufficiency test for the NoGo8+ design (oracle diagnostic measurement, not a proof).

Sigma_k(P) on the active set A (|A| <= 8):
  - point labels (u in T_B, u in T_W)                      [R+ safe sets, frozen contact folded in]
  - support graphs S_c (c = B, W): uv edge iff uv is an active-active board edge
                                   or u, v lie in one common FALSE c-record
  - blockers: false c-records of size <= k                 (capture witnesses)
  - mover
For k = 4 (design) and k = 3 (naive NoGo7-style) we canonicalise Sigma_k and check that every
class carries a single game value, over every 4x4 reachable position with |A| <= 8.
"""
import struct, sys, json, time
from collections import defaultdict, Counter
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import NB, bits, pc, decode, canon
from check_rplus import datum


def sig_key(d, kmax):
    A = d["A"]
    pts = list(bits(A))
    pid = {p: j for j, p in enumerate(pts)}
    labels = [("p", bool(d["T"][0] >> p & 1), bool(d["T"][1] >> p & 1)) for p in pts]
    adj = [set() for _ in pts]
    etype = defaultdict(set)
    for c in (0, 1):
        for p in pts:
            for q in bits(NB[p] & A):
                if p < q: etype[(p, q)].add(c)
        for S in d["fal"][c]:
            l = list(bits(S))
            for a in range(len(l)):
                for b in range(a + 1, len(l)):
                    etype[(l[a], l[b])].add(c)
    for (p, q), cs in etype.items():
        k = len(labels); labels.append(("e", tuple(sorted(cs)))); adj.append({pid[p], pid[q]})
        adj[pid[p]].add(k); adj[pid[q]].add(k)
    for c in (0, 1):
        for S in d["fal"][c]:
            if pc(S) <= kmax:
                k = len(labels); labels.append(("b", c)); adj.append(set())
                for p in bits(S):
                    adj[k].add(pid[p]); adj[pid[p]].add(k)
    return (d["turn"], canon(labels, adj))


def main():
    raw = open(sys.argv[1] if len(sys.argv) > 1 else "../data/orbits_all.bin", "rb").read()
    recs = [struct.unpack_from("<iBBBB", raw, k) for k in range(0, len(raw), 8)]
    cls = {4: defaultdict(set), 3: defaultdict(set)}
    clsA = {4: defaultdict(set), 3: defaultdict(set)}
    nA = Counter(); t0 = time.time(); n = 0
    for i, rank, code, osz, _ in recs:
        bm, wm = decode(i)
        d = datum(bm, wm)
        a = pc(d["A"])
        if a > 8:
            continue
        n += 1
        if n % 50000 == 0: print(n, round(time.time() - t0), "s", flush=True)
        nA[a] += osz
        for k in (4, 3):
            key = sig_key(d, k)
            cls[k][key].add(code == 1)
            clsA[k][key].add((a, rank))
    res = {"states_with_A_le8_by_A": dict(sorted(nA.items())), "orbits_tested": n}
    for k in (4, 3):
        c = cls[k]
        confl = [key for key, v in c.items() if len(v) > 1]
        byA = Counter(min(a for a, _ in clsA[k][key]) for key in c)
        res[f"k{k}"] = {"classes": len(c), "value_conflicts": len(confl),
                        "classes_by_A": dict(sorted(byA.items())),
                        "conflict_A_rank": sorted({ar for key in confl for ar in clsA[k][key]})[:20]}
    res["seconds"] = round(time.time() - t0)
    json.dump(res, open(sys.argv[2] if len(sys.argv) > 2 else "../data/check_sig8.json", "w"), indent=1)
    print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
