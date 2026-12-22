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
import hashlib, json, os, subprocess, sys
from collections import Counter, defaultdict
from r06_common import load_orbits, decode, datum, local, relabel, dline
from diag_lowrank import NB, PERM, bits, pc

EXPECTED_ORBITS_SHA256 = "864fb1d8489faa13f67fe3194bdcb7f7ba0ab49989e597aa4ddcd16f53469661"
EXPECTED_OPEN_ORBITS = 70036
EXPECTED_OPEN_POSITIONS = 557841

INVOL = [g for g in range(8) if all(PERM[g][PERM[g][p]] == p for p in range(16)) and any(PERM[g][p] != p for p in range(16))]
ROT180_G = next(g for g in INVOL if all(PERM[g][p] == 15 - p for p in range(16)))


def preserves_gamma(pts, sig):
    """Return True iff the local involution sig is an automorphism of Gamma = G[A]."""
    idx = {p: u for u, p in enumerate(pts)}
    g_adj = [0] * len(pts)
    for u, p in enumerate(pts):
        for q in bits(NB[p]):
            if q in idx:
                g_adj[u] |= 1 << idx[q]
    return all((g_adj[u] >> v & 1) == (g_adj[sig[u]] >> sig[v] & 1)
               for u in range(len(pts)) for v in range(u + 1, len(pts)))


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
    allow_partial = "--allow-partial" in sys.argv[1:]
    orbits_path = "../data/orbits_all.bin"
    raw_orbits = open(orbits_path, "rb").read()
    if len(raw_orbits) % 8 != 0:
        raise RuntimeError("orbits_all.bin has truncated 8-byte record (%d bytes)" % len(raw_orbits))
    if not allow_partial:
        orb_sha = hashlib.sha256(raw_orbits).hexdigest()
        if orb_sha != EXPECTED_ORBITS_SHA256:
            raise RuntimeError("orbits_all.bin SHA-256 %s differs from expected %s (pass --allow-partial for a subset)" % (orb_sha, EXPECTED_ORBITS_SHA256))
    recs = [r for r in load_orbits(orbits_path) if r[1] <= 7]
    cap = 200
    max_candidates = 0
    cap_hit = False
    nongeo_gamma_preserved = 0
    nongeo_gamma_violated = 0
    jobs = []            # (rep index, kind, k, sig)
    info = []
    lines = []
    for i, rank, code, osz in recs:
        bm, wm = decode(i)
        n, S, F, T, mover, pts = local(datum(bm, wm))
        if n < 9: continue
        idx = {p: u for u, p in enumerate(pts)}
        geo = set()
        geo_sigs = {}
        for g in INVOL:
            if sum(1 << PERM[g][p] for p in bits(bm)) == wm:
                nfix = sum(1 for p in pts if PERM[g][p] == p)
                geo.add(nfix)
                geo_sigs[tuple(idx[PERM[g][p]] for p in pts)] = (g, nfix)
        rec = dict(rank=rank, code=1 if code == 1 else 2, osz=osz, n=n, mover=mover, geo=geo,
                   geo_sigs=geo_sigs, key=set(), full=set(), t8=set(), ok_full=set(), ok_t8=set(),
                   full_sigs=set(), ok_full_sigs=set())
        ri = len(info); info.append(rec)
        fam = [set(F[0]), set(F[1])]
        cands = swap_involutions(n, S[0], S[1], T[0], T[1], cap=cap)
        if len(cands) > max_candidates: max_candidates = len(cands)
        if len(cands) >= cap: cap_hit = True
        for sig in cands:
            k = sum(1 for v in range(n) if sig[v] == v)
            rec["key"].add(k)
            m = 1 - mover if k == 0 else mover           # mirror player
            im = [{relabel(R, sig) for R in fam[0]}, {relabel(R, sig) for R in fam[1]}]
            if im[0] == fam[1]:
                rec["full"].add(k)
                rec["full_sigs"].add(sig)
                if sig not in geo_sigs:
                    if preserves_gamma(pts, sig):
                        nongeo_gamma_preserved += osz
                    else:
                        nongeo_gamma_violated += osz
                jobs.append((ri, "full", k, sig)); lines.append(dline(n, mover, T, S, F, sig))
            elif im[1 - m] <= fam[m]:                    # sig(F_opponent) ⊆ F_mirror-player
                rec["t8"].add(k)
                FA = [None, None]; FA[m] = sorted(im[1 - m]); FA[1 - m] = F[1 - m]
                jobs.append((ri, "t8", k, sig)); lines.append(dline(n, mover, T, S, FA, sig))
                FB_ = [None, None]; FB_[m] = F[m]; FB_[1 - m] = sorted(im[m])
                jobs.append((ri, "t8", k, sig)); lines.append(dline(n, mover, T, S, FB_, sig))
    total_open_pos = sum(r["osz"] for r in info)
    if not info:
        raise RuntimeError("no open (rank <= 7, |A| >= 9) orbit was loaded")
    if not allow_partial and (len(info) != EXPECTED_OPEN_ORBITS or total_open_pos != EXPECTED_OPEN_POSITIONS):
        raise RuntimeError("expected %d open orbits (%d positions), got %d (%d); pass --allow-partial for a subset" %
                           (EXPECTED_OPEN_ORBITS, EXPECTED_OPEN_POSITIONS, len(info), total_open_pos))
    if cap_hit:
        raise RuntimeError("swap_involutions hit search cap %d" % cap)
    if nongeo_gamma_violated != 0:
        raise RuntimeError("non-geometric full symmetry violated Gamma on %d positions" % nongeo_gamma_violated)
    exe = "./r06solve" if os.path.exists("./r06solve") else "./r06solve.exe"
    if jobs:
        proc = subprocess.run([exe], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True)
        out = proc.stdout.split()
    else:
        out = []
    if len(out) != len(jobs):
        raise RuntimeError("r06solve returned %d tokens for %d jobs" % (len(out), len(jobs)))
    bad_tok = [r for r in out if r not in ("0", "1")]
    if bad_tok:
        raise RuntimeError("unexpected r06solve output token(s): %r" % (bad_tok[:5],))
    contradictions = 0
    for (ri, kind, k, sig), r in zip(jobs, out):
        if r == "1":
            rec = info[ri]
            rec["ok_full" if kind == "full" else "ok_t8"].add(k)
            if kind == "full":
                rec["ok_full_sigs"].add(sig)
            if rec["code"] != (2 if k == 0 else 1): contradictions += 1
    if contradictions:
        raise RuntimeError("mirror contradictions with oracle: %d" % contradictions)

    def tally(sel):
        c = Counter(); o = Counter()
        for r in info:
            for name in ("geo", "key", "full", "t8", "ok_full", "ok_t8"):
                for k in (0, 1):
                    if k in r[name] and sel(r): c[f"{name}_{k}fix"] += r["osz"]; o[f"{name}_{k}fix"] += 1
            if sel(r):
                c["positions"] += r["osz"]; o["positions"] += 1
                if r["ok_full"]:
                    c["decided_by_full_symmetry"] += r["osz"]; o["decided_by_full_symmetry"] += 1
                    if all(sig in r["geo_sigs"] and r["geo_sigs"][sig][0] == ROT180_G for sig in r["ok_full_sigs"]):
                        c["decided_by_rot180"] += r["osz"]; o["decided_by_rot180"] += 1
                if any(sig not in r["geo_sigs"] for sig in r["ok_full_sigs"]):
                    c["decided_nongeometric"] += r["osz"]; o["decided_nongeometric"] += 1
                if r["ok_t8"] and not r["ok_full"]: c["decided_only_via_T8"] += r["osz"]; o["decided_only_via_T8"] += 1
                if any(sig not in r["geo_sigs"] for sig in r["full_sigs"]):
                    c["full_symmetric_nongeometric"] += r["osz"]; o["full_symmetric_nongeometric"] += 1
                if r["key"]: c["any_key_symmetry"] += r["osz"]; o["any_key_symmetry"] += 1
                if r["full"]: c["any_full_symmetry"] += r["osz"]; o["any_full_symmetry"] += 1
                if r["t8"]: c["any_T8_reachable_symmetry"] += r["osz"]; o["any_T8_reachable_symmetry"] += 1
        return dict(positions=dict(sorted(c.items())), d8_orbits=dict(sorted(o.items())))

    res = dict(mirror_jobs=len(jobs), contradictions_with_oracle=contradictions,
               max_key_involutions=max_candidates, search_cap=cap, cap_hit=cap_hit,
               nongeo_gamma_preserved=nongeo_gamma_preserved, nongeo_gamma_violated=nongeo_gamma_violated,
               all=tally(lambda r: True),
               by_rank={rk: tally(lambda r, rk=rk: r["rank"] == rk) for rk in range(8)})
    with open("../data/r06_sym.json", "w") as fp:
        json.dump(res, fp, indent=1)
    print(json.dumps(res["all"], indent=1))
    for rk in range(8):
        p = res["by_rank"][rk]["positions"]
        print(rk, {k: p.get(k, 0) for k in ("positions", "any_key_symmetry", "any_full_symmetry", "decided_by_full_symmetry", "decided_by_rot180", "decided_nongeometric", "any_T8_reachable_symmetry", "decided_only_via_T8")})
    print("max_key_involutions", max_candidates, "cap_hit", cap_hit, "nongeo_gamma_preserved", nongeo_gamma_preserved, "contradictions", contradictions)


if __name__ == "__main__":
    main()
