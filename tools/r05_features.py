"""R05-1a: interpretable static features of every rank-8 D8 orbit (oracle diagnostic measurement, not a proof).
Mover m = Black (rank 8), opponent o = White.  Output: ../data/r05_rank8_features.npz  (X, y, w, names)
"""
import sys, struct
import numpy as np
sys.path.insert(0, __file__.replace("\\", "/").rsplit("/", 1)[0])
from diag_lowrank import NB, bits, pc, decode, groups
from check_rplus import datum

def comps(nodes, adj):
    rest, out = nodes, []
    while rest:
        s = rest & -rest; c = s; fr = s
        while fr:
            p = (fr & -fr).bit_length() - 1; fr &= fr - 1
            nb = adj[p] & nodes & ~c; c |= nb; fr |= nb
        rest &= ~c; out.append(c)
    return out

def graph_feats(A, adj):
    pts = list(bits(A))
    deg = [pc(adj[p] & A) for p in pts] or [0]
    cs = comps(A, adj)
    cut = sum(1 for p in pts if len(comps(A & ~(1 << p), adj)) > len(cs))
    tri = sum(1 for i, a in enumerate(pts) for j, b in enumerate(pts[i + 1:], i + 1) if adj[a] >> b & 1
              for c in pts[j + 1:] if adj[a] >> c & 1 and adj[b] >> c & 1)
    edges = sum(deg) // 2
    return [edges, max(deg), min(deg), sum(1 for d in deg if d == 0), len(cs), max((pc(c) for c in cs), default=0), cut, tri]

GN = ["edges", "maxdeg", "mindeg", "isolated", "ncomp", "maxcomp", "cutvert", "triangles"]
names = ["nA", "beta", "T_m", "T_o", "T_both", "L_m", "L_o", "excl_m", "excl_o", "shared_legal"]
for c in ("m", "o"):
    names += [f"fal{c}_1", f"fal{c}_2", f"fal{c}_3", f"fal{c}_4+", f"groups_{c}", f"atari_{c}", f"eye_{c}"]
names += [f"Gamma_{g}" for g in GN] + [f"S_m_{g}" for g in GN] + [f"S_o_{g}" for g in GN]
names += ["lib_shared_pts", "S_m_minus_S_o_edges", "S_o_minus_S_m_edges"]

raw = open("../data/orbits_all.bin", "rb").read()
X, y, w = [], [], []
for k in range(0, len(raw), 8):
    i, rank, code, osz, _ = struct.unpack_from("<iBBBB", raw, k)
    if rank != 8: continue
    bm, wm = decode(i)
    d = datum(bm, wm); A = d["A"]; E = ~(bm | wm) & 0xFFFF
    LB, LW = d["LB"], d["LW"]
    f = [pc(A), pc(E & ~A), pc(d["T"][0]), pc(d["T"][1]), pc(d["T"][0] & d["T"][1]),
         pc(LB), pc(LW), pc(LB & ~LW), pc(LW & ~LB), pc(LB & LW)]
    for c, stones in ((0, bm), (1, wm)):
        sizes = [pc(S) for S in d["fal"][c]]
        gs = groups(stones, E)
        f += [sizes.count(1), sizes.count(2), sizes.count(3), sum(1 for s in sizes if s >= 4),
              len(gs), sum(1 for _, lib in gs if pc(lib) == 1),
              sum(1 for p in bits(E) if NB[p] & ~stones == 0)]
    G = {p: NB[p] & A for p in bits(A)}
    S = []
    for c in (0, 1):
        a = dict(G)
        for R in d["fal"][c]:
            for p in bits(R): a[p] |= R & ~(1 << p)
        S.append(a)
    f += graph_feats(A, G) + graph_feats(A, S[0]) + graph_feats(A, S[1])
    inB = 0; inW = 0
    for R in d["fal"][0]: inB |= R
    for R in d["fal"][1]: inW |= R
    eB = {(p, q) for p in bits(A) for q in bits(S[0][p]) if p < q}
    eW = {(p, q) for p in bits(A) for q in bits(S[1][p]) if p < q}
    f += [pc(inB & inW), len(eB - eW), len(eW - eB)]
    X.append(f); y.append(1 if code == 1 else 0); w.append(osz)
X = np.array(X, dtype=np.int16); y = np.array(y, dtype=np.int8); w = np.array(w, dtype=np.int32)
np.savez("../data/r05_rank8_features.npz", X=X, y=y, w=w, names=np.array(names))
print(X.shape, "Black WIN share (states):", float((w * y).sum() / w.sum()))
