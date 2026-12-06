"""R06 item 2: abstract colour-swapping symmetry of R+ data on the residual (rank <= 7, |A| >= 9)
(oracle diagnostic measurement, not a proof).

For every residual D8 orbit:
  key symmetry  : involution sig of the active points with <= 1 fixed point, S_B <-> S_W and T_B <-> T_W
  full symmetry : additionally sig(F_B) = F_W        (the whole generalised datum is colour-swap symmetric)
  geometric     : the position itself is antisymmetric under a board involution (rot180, reflections)
  mirror        : pure mirror strategy on the abstract game (r06solve.exe M lines).
                  0 fixed points: the NON-mover mirrors -> success decides "mover loses"   (T5.2 type)
                  1 fixed point : the mover takes it, then mirrors -> success decides "mover wins" (T7.3 type)
  via T8        : key symmetry only, but sig(F_loser) ⊆ F_winner for the mirror player = winner; then the mirror
                  player's surplus records are deleted (variant A) or the opponent gets the mirrored records
                  (variant B) — both are lowerings for the mirror player — and the mirror strategy is run there.
Output: data/r06_sym.json
"""
import json, os, subprocess, sys
from collections import Counter, defaultdict
from r06_common import load_orbits, decode, datum, local, relabel, dline
from diag_lowrank import PERM, bits, pc

INVOL = [g for g in range(8) if all(PERM[g][PERM[g][p]] == p for p in range(16)) and any(PERM[g][p] != p for p in range(16))]


def swap_involutions(n, SB, SW, TB, TW, maxfix=1, cap=200):
    inv = [(TB >> v & 1, TW >> v & 1, pc(SB[v]), pc(SW[v])) for v in range(n)]
    swp = [(b, a, d, c) for a, b, c, d in inv]
    if sorted(inv) != sorted(swp): return []
    sig = [-1] * n; out = []

    def rec(nfix):
        if len(out) >= cap: return
        v = next((u for u in range(n) if sig[u] < 0), None)
        if v is None: out.append(tuple(sig)); return
        for w in range(v, n):
            if sig[w] >= 0: continue
            if w == v:
                if nfix >= maxfix or inv[v] != swp[v]: continue
            elif inv[w] != swp[v]: continue
            sig[v] = w; sig[w] = v
            ok = True
            for x in ((v,) if w == v else (v, w)):
                sx = sig[x]
                for u in range(n):
                    su = sig[u]
                    if su >= 0 and (SB[x] >> u & 1) != (SW[sx] >> su & 1): ok = False; break
                if not ok: break
            if ok: rec(nfix + (w == v))
            sig[v] = -1; sig[w] = -1
    rec(0)
    return out


def main():
    recs = [r for r in load_orbits() if r[1] <= 7]
    jobs = []            # (rep index, kind, nfix, line)
    info = []
    lines = []
    for i, rank, code, osz in recs:
        bm, wm = decode(i)
        n, S, F, T, mover, pts = local(datum(bm, wm))
        if n < 9: continue
        geo = set()
        for g in INVOL:
            if sum(1 << PERM[g][p] for p in bits(bm)) == wm:
                geo.add(sum(1 for p in pts if PERM[g][p] == p))
        rec = dict(rank=rank, code=1 if code == 1 else 2, osz=osz, n=n, mover=mover, geo=geo, key=set(), full=set(), t8=set(), ok_full=set(), ok_t8=set())
        ri = len(info); info.append(rec)
        fam = [set(F[0]), set(F[1])]
        for sig in swap_involutions(n, S[0], S[1], T[0], T[1]):
            k = sum(1 for v in range(n) if sig[v] == v)
            rec["key"].add(k)
            m = 1 - mover if k == 0 else mover           # mirror player
            im = [{relabel(R, sig) for R in fam[0]}, {relabel(R, sig) for R in fam[1]}]
            if im[0] == fam[1]:
                rec["full"].add(k)
                jobs.append((ri, "full", k)); lines.append(dline(n, mover, T, S, F, sig))
            elif im[1 - m] <= fam[m]:                    # sig(F_opponent) ⊆ F_mirror-player
                rec["t8"].add(k)
                FA = [None, None]; FA[m] = sorted(im[1 - m]); FA[1 - m] = F[1 - m]
                jobs.append((ri, "t8", k)); lines.append(dline(n, mover, T, S, FA, sig))
                FB_ = [None, None]; FB_[m] = F[m]; FB_[1 - m] = sorted(im[m])
                jobs.append((ri, "t8", k)); lines.append(dline(n, mover, T, S, FB_, sig))
    exe = "./r06solve" if os.path.exists("./r06solve") else "./r06solve.exe"
    out = subprocess.run([exe], input="\n".join(lines) + "\n", capture_output=True, text=True).stdout.split()
    assert len(out) == len(jobs)
    contradictions = 0
    for (ri, kind, k), r in zip(jobs, out):
        if r == "1":
            rec = info[ri]
            rec["ok_full" if kind == "full" else "ok_t8"].add(k)
            if rec["code"] != (2 if k == 0 else 1): contradictions += 1

    def tally(sel):
        c = Counter(); o = Counter()
        for r in info:
            for name in ("geo", "key", "full", "t8", "ok_full", "ok_t8"):
                for k in (0, 1):
                    if k in r[name] and sel(r): c[f"{name}_{k}fix"] += r["osz"]; o[f"{name}_{k}fix"] += 1
            if sel(r):
                c["positions"] += r["osz"]; o["positions"] += 1
                if r["ok_full"]: c["decided_by_full_symmetry"] += r["osz"]; o["decided_by_full_symmetry"] += 1
                if r["ok_full"] and not (r["ok_full"] & r["geo"]): c["decided_nongeometric"] += r["osz"]; o["decided_nongeometric"] += 1
                if r["ok_t8"] and not r["ok_full"]: c["decided_only_via_T8"] += r["osz"]; o["decided_only_via_T8"] += 1
                if r["full"] and not r["geo"]: c["full_symmetric_nongeometric"] += r["osz"]; o["full_symmetric_nongeometric"] += 1
                if r["key"]: c["any_key_symmetry"] += r["osz"]; o["any_key_symmetry"] += 1
                if r["full"]: c["any_full_symmetry"] += r["osz"]; o["any_full_symmetry"] += 1
                if r["t8"]: c["any_T8_reachable_symmetry"] += r["osz"]; o["any_T8_reachable_symmetry"] += 1
        return dict(positions=dict(sorted(c.items())), d8_orbits=dict(sorted(o.items())))

    res = dict(mirror_jobs=len(jobs), contradictions_with_oracle=contradictions, all=tally(lambda r: True),
               by_rank={rk: tally(lambda r, rk=rk: r["rank"] == rk) for rk in range(8)})
    json.dump(res, open("../data/r06_sym.json", "w"), indent=1)
    print(json.dumps(res["all"], indent=1))
    for rk in range(8):
        p = res["by_rank"][rk]["positions"]
        print(rk, {k: p.get(k, 0) for k in ("positions", "any_key_symmetry", "any_full_symmetry", "decided_by_full_symmetry", "decided_nongeometric", "any_T8_reachable_symmetry", "decided_only_via_T8")})
    print("contradictions", contradictions)


if __name__ == "__main__":
    main()
