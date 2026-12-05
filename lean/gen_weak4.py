#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen_weak4.py -- turns the 935 nodes of the 4x4 weak-solution certificate into Lean theorems (Weak4/).

The certificate and the verifier are only read (the verifier is loaded read-only, no bytecode is written).
There is one theorem per node (Weak4.win_Nxxxx : WhiteWins b w), and the nodes are split into shards bottom-up.

    Weak4/R7_01 .. R7_NN   rank-7 T6 terminals         (at most R7_SIZE per shard)
    Weak4/R5T              rank-5 T5.2 terminals
    Weak4/R5_01 .. R5_NN   rank-5 expanded nodes       (at most R5_SIZE per shard)
    Weak4/R3               rank-3 expanded nodes
    Weak4/Main             rank-1 expanded nodes + the root theorem nogo4x4_weak_solution
    Weak4/Audit            #check / #print axioms
    Weak4.lean             library root

This generator is not trusted: every generated theorem is checked by the Lean kernel.
All conditions on the board are Bool equations, closed by decide +kernel (pure kernel computation).

    python gen_weak4.py            # writes Weak4/, Weak4.lean and weak4_shards.txt
"""
import os, sys
sys.dont_write_bytecode = True
import importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.normpath(os.path.join(HERE, "..", "certificates", "weak4_white_win"))


def load_verifier():
    """Loads certificates/weak4_white_win/verify_weak4.py read-only and uses its functions as they are."""
    spec = importlib.util.spec_from_file_location("verify_weak4", os.path.join(CERT_DIR, "verify_weak4.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


vw = load_verifier()


def read_cert():
    nodes, order = {}, []
    for line in open(os.path.join(CERT_DIR, "certificate.txt"), encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#"): continue
        head, tail = line.split("|")
        name, rk, board, arrow, mv = head.split()
        bm, wm = vw.parse_board(board)
        nodes[name] = dict(name=name, rank=int(rk[1:]), bm=bm, wm=wm, move=vw.unsq(mv), tail=tail.split())
        order.append(name)
    return nodes, order


def cert_items():
    """Sorts the nodes of the certificate into T6 terminals, T5.2 terminals and expanded nodes."""
    nodes, order = read_cert()
    t6_direct, t6_edge, t52, expanded = [], [], [], []
    for name in order:
        nd = nodes[name]
        qb, qw = nd["bm"], nd["wm"] | 1 << nd["move"]
        tail = nd["tail"]
        if tail == ["T6"]:
            t6_direct.append((name, qb, qw))
        elif len(tail) == 1 and tail[0].startswith("T5.2:"):
            t52.append((name, qb, qw, tail[0][5:]))
        else:
            edges, t6m = [], 0
            for item in tail:
                s, target = item.split(">")
                q = vw.unsq(s)
                if target == "T6":
                    t6m |= 1 << q
                    t6_edge.append((name + "_" + s, qb | 1 << q, qw))
                else:
                    edges.append((q, nodes[target]["bm"], nodes[target]["wm"]))
            expanded.append((name, nd["bm"], nd["wm"], nd["rank"], nd["move"], t6m, edges))
    return nodes, order, t6_direct, t6_edge, t52, expanded


R7_SIZE = 56
R5_SIZE = 43
OUT = "Weak4"

def hx(x): return "0x%04X" % x

def chunks(xs, size):
    k = -(-len(xs) // size)                      # number of shards
    base, extra = divmod(len(xs), k)
    out, i = [], 0
    for j in range(k):
        n = base + (1 if j < extra else 0)
        out.append(xs[i:i + n]); i += n
    return out

def main():
    os.chdir(HERE)
    nodes, order, t6_direct, t6_edge, t52, expanded = cert_items()
    kind = {n: "t6" for n, _, _ in t6_direct}
    kind.update({n: "t52" for n, _, _, _ in t52})
    exp = {e[0]: e for e in expanded}
    kind.update({n: "exp" for n in exp})
    assert len(kind) == len(order) == len(set(order))
    name_of = {}
    for n in order:
        key = (nodes[n]["bm"], nodes[n]["wm"])
        assert key not in name_of, "two nodes with the same board"
        name_of[key] = n
    by = lambda r, k: sorted(n for n in order if nodes[n]["rank"] == r and kind[n] == k)
    for n in order:
        assert (nodes[n]["rank"], kind[n]) in ((7, "t6"), (5, "exp"), (5, "t52"), (3, "exp"), (1, "exp")), n

    shards = []                                   # (module name, description, list of nodes)
    for i, c in enumerate(chunks(by(7, "t6"), R7_SIZE), 1):
        shards.append(("R7_%02d" % i, "rank-7 T6 terminals", c))
    shards.append(("R5T", "rank-5 T5.2 terminals", by(5, "t52")))
    for i, c in enumerate(chunks(by(5, "exp"), R5_SIZE), 1):
        shards.append(("R5_%02d" % i, "rank-5 expanded nodes", c))
    shards.append(("R3", "rank-3 expanded nodes", by(3, "exp")))
    shards.append(("Main", "rank-1 expanded nodes and the root", by(1, "exp")))
    shard_of = {n: m for m, _, ns in shards for n in ns}
    assert len(shard_of) == len(order)

    def node_lines(n):
        nd = nodes[n]
        b, ww, v, k = nd["bm"], nd["wm"], nd["move"], kind[n]
        deps, L = set(), []
        if k in ("t6", "t52"):
            lem = "node_of_t6" if k == "t6" else "node_of_t52"
            L.append("theorem win_%s : WhiteWins %s %s :=" % (n, hx(b), hx(ww)))
            L.append("  %s (v := %d) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)" % (lem, v))
            return L, deps
        name, bm, wm, rank, mv, t6m, edges = exp[n]
        emap = {}
        for q, tb, tw in edges:
            assert q not in emap and not (t6m >> q & 1)
            emap[q] = (tb, tw)
        L.append("theorem win_%s : WhiteWins %s %s :=" % (n, hx(b), hx(ww)))
        L.append("  node_of_edges' (v := %d) (by decide +kernel) (by decide) (by decide +kernel) (fun hq =>" % mv)
        L.append("    forall16")
        for q in range(16):
            if q in emap:
                tb, tw = emap[q]
                t = name_of[(tb, tw)]
                assert nodes[t]["rank"] == rank + 2
                deps.add(shard_of[t])
                L.append("      (edge_of_node (tb := %s) (tw := %s) (by decide +kernel) win_%s)" % (hx(tb), hx(tw), t))
            elif t6m >> q & 1:
                L.append("      (edge_of_t6 hq (by decide) (by decide +kernel))")
            else:
                L.append("      (edge_illegal (by decide +kernel))")
        L[-1] += ")"
        return L, deps

    def root_lines():
        r1 = {vw.canonical(nodes[n]["bm"], nodes[n]["wm"]): n for n in by(1, "exp")}
        L = ["theorem nogo4x4_weak_solution : NoGo4.WeakSolution4x4 :=", "  NoGo4.root_of_edges", "    (NoGo4.forall16"]
        for q in range(16):
            t = r1[vw.canonical(1 << q, 0)]
            L.append("      (NoGo4.edge_of_node (tb := %s) (tw := %s) (by decide +kernel) Weak4.win_%s)"
                     % (hx(nodes[t]["bm"]), hx(nodes[t]["wm"]), t))
        L[-1] += ")"
        return L

    os.makedirs(OUT, exist_ok=True)
    for f in os.listdir(OUT):
        if f.endswith(".lean"): os.remove(os.path.join(OUT, f))
    total = 0
    for mod, desc, ns in shards:
        body, deps = [], set()
        for n in ns:
            L, d = node_lines(n)
            body += L + [""]; deps |= d
        deps.discard(mod)
        out = ["/-", "Weak4.%s -- %d %s (%s .. %s).  Generated by gen_weak4.py; do not edit by hand." % (
                   mod, len(ns), desc, ns[0], ns[-1]),
               "Source: certificates/weak4_white_win/certificate.txt.  One theorem per node, win_Nxxxx : WhiteWins blackMask whiteMask.", "-/",
               "import NoGo4.Cert"]
        out += ["import Weak4.%s" % d for d in sorted(deps)]
        out += ["namespace Weak4", "open NoGo4", ""] + body + ["end Weak4"]
        if mod == "Main":
            out += ["", "/-- Weak solution of 4x4 NoGo: on the empty board (Black to move) Black loses.  The statement uses only the rules of NoGo4.Spec. -/"] + root_lines()
        open(os.path.join(OUT, mod + ".lean"), "w", encoding="utf-8", newline="\n").write("\n".join(out) + "\n")
        total += len(ns)
    assert total == len(order) == 935
    audit = ["/-", "Weak4.Audit -- final audit of the weak solution.  Generated by gen_weak4.py; do not edit by hand.", "-/", "import Weak4.Main", "",
             "#check @nogo4x4_weak_solution", "#print axioms nogo4x4_weak_solution", "",
             "/-- Checks once more that the type is exactly NoGo4.WeakSolution4x4 (otherwise the build fails here). -/",
             "example : NoGo4.WeakSolution4x4 := nogo4x4_weak_solution", "",
             "#print NoGo4.WeakSolution4x4", "#print NoGo4.BlackLoses"]
    open(os.path.join(OUT, "Audit.lean"), "w", encoding="utf-8", newline="\n").write("\n".join(audit) + "\n")
    open("Weak4.lean", "w", encoding="utf-8", newline="\n").write(
        "-- Formal proof of the 935 nodes of the 4x4 weak solution.  Generated by gen_weak4.py; do not edit by hand.\nimport Weak4.Audit\n")
    open("weak4_shards.txt", "w", encoding="utf-8", newline="\n").write(
        "".join("%s %d\n" % (m, len(ns)) for m, _, ns in shards) + "Audit 0\n")
    for m, d, ns in shards: print("Weak4.%-6s %-36s %3d" % (m, d, len(ns)))
    print("nodes %d, shards %d" % (total, len(shards)))

if __name__ == "__main__":
    main()
