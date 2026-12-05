"""Oracle diagnostic for NoGo 4x4 rank<=8 terrain (oracle diagnostic measurement, not a proof).

Input : data/orbits_rank_le8.bin from `oracle4.exe --dump <file> 8`
        (one record per D8 orbit: int32 canonical id, rank, code, orbit size, oneply)
Output: data/diag_lowrank.json (all tables), progress on stdout.

Cell p = r*4 + c, coordinate a1 = (col a, row 1). Ternary id digit p: 0 empty, 1 Black, 2 White.
All measured properties are D8-invariant, so each orbit is processed once and weighted by its size.
"""
import json, struct, sys, time
from collections import Counter, defaultdict

N = 16
NB = [0] * N
for p in range(N):
    r, c = divmod(p, 4)
    m = 0
    if r > 0: m |= 1 << (p - 4)
    if r < 3: m |= 1 << (p + 4)
    if c > 0: m |= 1 << (p - 1)
    if c < 3: m |= 1 << (p + 1)
    NB[p] = m
BITS = [[p for p in range(N) if m >> p & 1] for m in range(1 << 16)] if False else None
pc = int.bit_count


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


def sq(p):
    return "abcd"[p % 4] + str(p // 4 + 1)


def decode(i):
    bm = wm = 0
    for p in range(N):
        d = i % 3
        i //= 3
        if d == 1: bm |= 1 << p
        elif d == 2: wm |= 1 << p
    return bm, wm


def groups(stones, empty):
    """list of (stone mask, liberty mask)"""
    out, rest = [], stones
    while rest:
        seed = rest & -rest
        g = seed
        frontier = seed
        while frontier:
            nb = 0
            for p in bits(frontier):
                nb |= NB[p]
            new = nb & stones & ~g
            g |= new
            frontier = new
        lib = 0
        for p in bits(g):
            lib |= NB[p]
        out.append((g, lib & empty))
        rest &= ~g
    return out


def legal_mask(own_groups, opp_groups, empty):
    """points where the owner of own_groups may legally play"""
    atari = 0  # opponent groups with a single liberty: playing there captures -> illegal
    for _, lib in opp_groups:
        if pc(lib) == 1:
            atari |= lib
    res = 0
    for p in bits(empty & ~atari):
        bp = 1 << p
        nl = NB[p] & empty
        for g, lib in own_groups:
            if g & NB[p]:
                nl |= lib
        if nl & ~bp:
            res |= bp
    return res


# ---------------------------------------------------------------- canonical labelling
def canon(labels, adj):
    """Canonical certificate of a vertex-coloured graph (individualisation-refinement).
    labels: list of hashable, adj: list of sets. Returns a hashable certificate."""
    n = len(labels)
    order = sorted(set(labels), key=repr)
    idx = {l: k for k, l in enumerate(order)}
    col0 = [idx[l] for l in labels]

    def refine(col):
        while True:
            sig = [(col[v], tuple(sorted(col[u] for u in adj[v]))) for v in range(n)]
            ss = sorted(set(sig))
            m = {s: k for k, s in enumerate(ss)}
            new = [m[s] for s in sig]
            if len(ss) == len(set(col)):
                return new
            col = new

    best = [None]

    def search(col):
        col = refine(col)
        cells = defaultdict(list)
        for v, c in enumerate(col):
            cells[c].append(v)
        if len(cells) == n:
            pos = col  # discrete: col[v] is the new index of v
            cert = (tuple(labels[v] for v in sorted(range(n), key=lambda v: pos[v])),
                    tuple(sorted((min(pos[v], pos[u]), max(pos[v], pos[u])) for v in range(n) for u in adj[v] if v < u)))
            if best[0] is None or cert < best[0]:
                best[0] = cert
            return
        # first smallest non-singleton cell, by colour
        target = min((c for c in cells if len(cells[c]) > 1), key=lambda c: (len(cells[c]), c))
        for v in cells[target]:
            c2 = [2 * c for c in col]
            c2[v] -= 1  # individualise v (unique colour just below its cell)
            search(c2)

    search(col0)
    return (tuple(order), best[0]) if n else (tuple(order), None)


def struct_key(A, adjA, ptlabel, records, turn):
    """records: list of (record label, frozenset of points). Build bipartite graph and canonise."""
    pts = list(bits(A))
    pid = {p: k for k, p in enumerate(pts)}
    labels = [("p",) + ptlabel(p) for p in pts]
    adj = [set() for _ in pts]
    for p in pts:
        for q in bits(adjA[p]):
            adj[pid[p]].add(pid[q])
    for lab, S in records:
        k = len(labels)
        labels.append(("r",) + lab)
        adj.append(set())
        for p in S:
            adj[k].add(pid[p]); adj[pid[p]].add(k)
    return (turn, canon(labels, adj))


def maximal(sets):
    sets = set(sets)
    return [s for s in sets if not any(s < t for t in sets)]


def illegal_for(Y, f, fal, tru, frz, adjA):
    """abstract legality: is point f illegal for colour Y given false/true record families."""
    X = 1 - Y
    if frozenset([f]) in fal[X]:
        return True  # would capture an X group
    if frz[f]:
        return False
    if any(f in S for S in tru[Y]):
        return False
    nl = set(bits(adjA[f]))
    for S in fal[Y]:
        if f in S:
            nl |= S
    nl.discard(f)
    return not nl


def guarded_delete(fal, tru, frz, adjA):
    fal = [set(fal[0]), set(fal[1])]
    changed, deletions = True, 0
    while changed:
        changed = False
        for X in (0, 1):
            for S in sorted(fal[X], key=lambda s: (len(s), sorted(s))):
                others = [M for M in fal[X] if M != S] + list(tru[X])
                if not any(S <= M for M in others):
                    continue
                post = [set(fal[0]), set(fal[1])]
                post[X].discard(S)
                if any(illegal_for(1 - X, f, post, tru, frz, adjA) for f in S):
                    fal = post
                    changed, deletions = True, deletions + 1
                    break
            if changed:
                break
    return fal, deletions


# H0 frame: fixed Black {a3,b1}, fixed White {a1,a2,b3,b4}
def m_of(*names):
    m = 0
    for s in names:
        m |= 1 << ((int(s[1]) - 1) * 4 + "abcd".index(s[0]))
    return m


PERM = []
for g in range(8):
    pm = []
    for p in range(N):
        r, c = divmod(p, 4)
        if g & 4: r, c = c, r
        rr = 3 - r if g & 1 else r
        cc = 3 - c if g & 2 else c
        pm.append(rr * 4 + cc)
    PERM.append(pm)


def img(mask, g):
    out = 0
    for p in bits(mask):
        out |= 1 << PERM[g][p]
    return out


H_B, H_W = m_of("a3", "b1"), m_of("a1", "a2", "b3", "b4")
H_FRAMES = sorted({(img(H_B, g), img(H_W, g)) for g in range(8)})


def main():
    src = sys.argv[1] if len(sys.argv) > 1 else "../data/orbits_rank_le8.bin"
    out = sys.argv[2] if len(sys.argv) > 2 else "../data/diag_lowrank.json"
    raw = open(src, "rb").read()
    recs = [struct.unpack_from("<iBBBB", raw, k) for k in range(0, len(raw), 8)]
    print("orbits", len(recs), flush=True)

    T = defaultdict(Counter)          # table name -> Counter
    keyvals = {"R": defaultdict(set), "Rdel": defaultdict(set), "Rplus": defaultdict(set)}
    keyrank = {"R": defaultdict(set), "Rdel": defaultdict(set), "Rplus": defaultdict(set)}
    canon_cache = {}
    t0 = time.time()
    for n_done, (i, rank, code, osz, oneply) in enumerate(recs):
        if n_done % 10000 == 0:
            print(n_done, round(time.time() - t0, 1), "s", flush=True)
        bm, wm = decode(i)
        E = ~(bm | wm) & 0xFFFF
        turn = 0 if pc(bm) == pc(wm) else 1  # 0 Black to move
        win = code == 1
        gB, gW = groups(bm, E), groups(wm, E)
        LB, LW = legal_mask(gB, gW, E), legal_mask(gW, gB, E)
        A = LB | LW
        F = E & ~A
        beta = pc(A)
        both = bm != 0 and wm != 0
        w = osz
        T["rank_states"][rank] += w
        T["rank_orbits"][rank] += 1
        T["rank_W"][rank] += w * win

        # ---- adopted assets
        G4 = both and beta <= 4
        A3 = both and beta <= 3
        Mfam = False
        if both:
            for gx, gy in ((gB, gW), (gW, gB)):
                if all(l == E for _, l in gx):
                    S = {l for _, l in gy}
                    if len(S) == 1:
                        S = S.pop()
                        if S and all(not (NB[o] & E) for o in bits(E & ~S)):
                            Mfam = True
        Hn8 = rank == 8 and any((bm & hb) == hb and (wm & hw) == hw for hb, hw in H_FRAMES)
        cover = G4 or Mfam or Hn8
        for name, flag in (("G4", G4), ("A3", A3), ("M", Mfam), ("H_n8", Hn8), ("union", cover),
                           ("G4&M", G4 and Mfam), ("G4&H", G4 and Hn8), ("M&H", Mfam and Hn8)):
            if flag:
                T["cover_" + name][rank] += w

        # ---- abstractions (exact, labelled; then canonical)
        adjA = {p: NB[p] & A for p in bits(A)}
        frz = {p: bool(NB[p] & F) for p in bits(A)}
        fal, tru = [set(), set()], [[], []]
        for X, gs in ((0, gB), (1, gW)):
            tr = []
            for _, lib in gs:
                la = frozenset(bits(lib & A))
                if lib & F:
                    if la: tr.append(la)
                else:
                    fal[X].add(la)
            tru[X] = maximal(tr)
        # R (adopted canonical reduction): false exact, true inclusion-maximal, point frozen tags
        recR = [(("F", X), S) for X in (0, 1) for S in fal[X]] + [(("T", X), S) for X in (0, 1) for S in tru[X]]
        # R + guarded false deletion
        fd, ndel = guarded_delete(fal, tru, frz, adjA)
        recD = [(("F", X), frozenset(S)) for X in (0, 1) for S in fd[X]] + [(("T", X), S) for X in (0, 1) for S in tru[X]]
        # R+ (unadopted proposal): true records -> union safe sets T_X, frozen tag folded into T_B and T_W
        TX = [set().union(*tru[X]) if tru[X] else set() for X in (0, 1)]
        recP = [(("F", X), S) for X in (0, 1) for S in fal[X]]
        for nm, recs_, lab in (("R", recR, lambda p: (frz[p],)),
                               ("Rdel", recD, lambda p: (frz[p],)),
                               ("Rplus", recP, lambda p: (frz[p] or p in TX[0], frz[p] or p in TX[1]))):
            pts = tuple(bits(A))
            raw_key = (nm, turn, A, tuple((p, lab(p)) for p in pts),
                       tuple(sorted((l, tuple(sorted(S))) for l, S in recs_)))
            k = canon_cache.get(raw_key)
            if k is None:
                k = struct_key(A, adjA, lab, recs_, turn)
                canon_cache[raw_key] = k
            keyvals[nm][k].add(win)
            keyrank[nm][k].add(rank)
        if ndel:
            T["guarded_deletions_states"][rank] += w

        # ---- residual profiling (outside union of adopted assets)
        excl_m = pc((LB if turn == 0 else LW) & ~(LW if turn == 0 else LB))
        excl_o = pc((LW if turn == 0 else LB) & ~(LB if turn == 0 else LW))
        # interaction components on A: adjacency + co-membership in any record
        parent = {p: p for p in bits(A)}

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for p in bits(A):
            for q in bits(adjA[p]):
                parent[find(p)] = find(q)
        for _, S in recR:
            S = list(S)
            for q in S[1:]:
                parent[find(S[0])] = find(q)
        ncomp = len({find(p) for p in bits(A)})
        # components of the empty-point graph (all empties, frozen included)
        ecomp, rest = 0, E
        while rest:
            seed = rest & -rest; g = seed; fr = seed
            while fr:
                nb = 0
                for p in bits(fr): nb |= NB[p]
                new = nb & E & ~g; g |= new; fr = new
            ecomp += 1; rest &= ~g
        decided1 = code == 3 or oneply
        scope = "resid" if not cover else "covered"
        T[scope + "_beta"][beta] += w
        T[scope + "_beta_by_rank"][f"{rank}:{beta}"] += w
        T[scope + "_frozen"][pc(F)] += w
        T[scope + "_icomp"][ncomp] += w
        T[scope + "_ecomp"][ecomp] += w
        T[scope + "_decided1"][bool(decided1)] += w
        T[scope + "_terminal"][code == 3] += w
        T[scope + "_excl_pair"][f"{excl_m}:{excl_o}"] += w
        T[scope + "_excl_rule_ok"][(excl_m > excl_o) == win] += w
        T[scope + "_anyexcl"][excl_m + excl_o > 0] += w
        T[scope + "_rank"][rank] += w
        T[scope + "_W"][win] += w

    # ---- reduction summaries
    red = {}
    for nm in keyvals:
        kv = keyvals[nm]
        red[nm] = {
            "classes": len(kv),
            "value_conflicts": sum(1 for s in kv.values() if len(s) > 1),
            "classes_spanning_ranks": sum(1 for s in keyrank[nm].values() if len(s) > 1),
        }
    res = {k: dict(sorted(v.items(), key=lambda kv: str(kv[0]))) for k, v in T.items()}
    res = {k: {str(a): b for a, b in v.items()} for k, v in res.items()}
    res["reductions"] = red
    res["orbits_total"] = len(recs)
    json.dump(res, open(out, "w"), indent=1, ensure_ascii=False)
    print(json.dumps(red), round(time.time() - t0, 1), "s")


if __name__ == "__main__":
    main()
