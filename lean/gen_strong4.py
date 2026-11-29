#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen_strong4.py -- Stage 2b: 4x4 강해결 증명서 전체를 Lean 모듈 (Strong4/) 로 옮긴다.

증명서 (certificates/strong4_full/certificate.txt) 는 strong4_data 를 통해 읽기만 한다.  결정적이다.
생성된 정리는 전부 Lean 커널이 검사하므로 이 생성기는 신뢰 대상이 아니다.

    Strong4/D/E{r}_{bb}.lean    자료: rank r 엔트리 샤드 def (Strong4.E{r}_{sss} : Tr), 한 파일에 BUNDLE 개
    Strong4/D/L{n}_{bb}.lean    자료: 돌 n 개 T6 단말 샤드 def (Strong4.L{n}_{sss} : Tr)
    Strong4/Dir/E{r}.lean       디렉터리 Strong4.ED{r} : Dir   (rank r 엔트리 샤드 전부)
    Strong4/Dir/L{n}.lean       디렉터리 Strong4.LD{n} : Dir   (돌 n 개 단말 샤드 전부)
    Strong4/P/E{r}_{sss}.lean   엔트리 샤드 하나의 검사 (by decide +kernel 하나)
    Strong4/P/L{n}_{sss}.lean   단말 샤드 하나: 단말마다 정리 하나 + Tr.all_node 로 조립
    Strong4/A/E{r}.lean, A/L{n} 디렉터리 모양대로 샤드 정리를 모은다
    Strong4/Table.lean          표 E, L 과 값 함수 Strong4.evalBoard
    Strong4/Main.lean           최종 정리.  Strong4/Audit.lean: 감사.  Strong4.lean: 루트.
    strong4_shards.txt          샤드 목록, strong4_stages/*.txt 단계별 빌드 대상

    python gen_strong4.py
"""
import os, sys, shutil
sys.dont_write_bytecode = True
import strong4_data as sd

LEAF_SIZE, ENTRY_SIZE, BUNDLE, CHUNK = 300, 250, 8, 50
OUT = "Strong4"
HEAD = "gen_strong4.py 가 만든 파일. 손으로 고치지 않는다."
LEAF_RANKS = (6, 7, 8)

def tr(items, depth=0):
    """정렬된 (열쇠, 값) 목록 -> 균형 이진 탐색 나무 항 (gen_strong4_gate.py 와 같은 모양)."""
    if not items: return ".leaf"
    m = len(items) // 2
    k, v = items[m]
    l, r = tr(items[:m], depth + 1), tr(items[m + 1:], depth + 1)
    if depth < 5 and len(items) > 6:
        pad = "\n" + "  " * (depth + 2)
        return "(.node%s%s %d %d%s%s)" % (pad, l, k, v, pad, r)
    return "(.node %s %d %d %s)" % (l, k, v, r)

def allterm(items, names):
    """tr(items) 와 같은 모양으로 항목별 정리를 모으는 증명 항."""
    if not items: return "Tr.all_leaf"
    m = len(items) // 2
    return "(Tr.all_node %s %s %s)" % (names[m], allterm(items[:m], names[:m]), allterm(items[m + 1:], names[m + 1:]))

def dirterm(shards):
    """[(def 이름, 첫 열쇠)] -> 디렉터리 항.  열쇠가 오른쪽 첫 열쇠 이상이면 오른쪽."""
    if len(shards) == 1: return "(.shard %s)" % shards[0][0]
    m = len(shards) // 2
    return "(.split %s %d %s)" % (dirterm(shards[:m]), shards[m][1], dirterm(shards[m:]))

def dirproof(names):
    """dirterm 과 같은 모양의 AllP 증명 항."""
    if len(names) == 1: return "(allP_shard %s)" % names[0]
    m = len(names) // 2
    return "(allP_split %s %s)" % (dirproof(names[:m]), dirproof(names[m:]))

def chunks(xs, size):
    k = -(-len(xs) // size)
    base, extra = divmod(len(xs), k)
    out, i = [], 0
    for j in range(k):
        n = base + (1 if j < extra else 0)
        out.append(xs[i:i + n]); i += n
    return out

def write(path, lines):
    path = os.path.join(OUT, path)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")

def head(mod, doc, imports):
    return ["/-", "Strong4.%s -- %s" % (mod, doc), HEAD, "-/"] + ["import %s" % i for i in imports] + \
           ["namespace Strong4", "open NoGo4", ""]

class Plan:
    def __init__(self, d):
        self.ent = {}    # r -> [(def 이름, 항목)]
        self.leaf = {}   # n -> [(def 이름, 항목)]
        for r in range(8):
            items = sorted(d.entries[r].items())
            self.ent[r] = [("E%d_%03d" % (r, i + 1), c) for i, c in enumerate(chunks(items, ENTRY_SIZE))]
        for n in LEAF_RANKS:
            items = sorted(d.leaves[n].items())
            self.leaf[n] = [("L%d_%03d" % (n, i + 1), c) for i, c in enumerate(chunks(items, LEAF_SIZE))]
        for n in range(1, 9):
            assert n in LEAF_RANKS or not d.leaves[n]
    def bundle(self, name):
        kind, i = name.split("_")
        return "D.%s_%02d" % (kind, (int(i) - 1) // BUNDLE + 1)
    def nextE(self, r): return "ED%d" % (r + 1) if r < 7 else "Dir.empty"
    def nextL(self, r): return "LD%d" % (r + 1) if r + 1 in LEAF_RANKS else "Dir.empty"
    def nextImports(self, r):
        out = []
        if r < 7: out.append("Strong4.Dir.E%d" % (r + 1))
        if r + 1 in LEAF_RANKS: out.append("Strong4.Dir.L%d" % (r + 1))
        return out

def gen_data(P):
    """자료 묶음과 디렉터리 모듈."""
    groups = {}
    for tab, kind in ((P.ent, "E"), (P.leaf, "L")):
        for r, shards in tab.items():
            for name, items in shards:
                groups.setdefault(P.bundle(name), []).append((name, items))
    for mod, shards in sorted(groups.items()):
        L = head(mod, "자료 묶음: 샤드 %d개 (%s .. %s)." % (len(shards), shards[0][0], shards[-1][0]), ["NoGo4.StrongCert"])
        for name, items in shards:
            L += ["/-- 샤드 %s: %d개, 열쇠 %d .. %d. -/" % (name, len(items), items[0][0], items[-1][0]),
                  "def %s : Tr :=" % name, "  " + tr(items), ""]
        write(mod.replace(".", "/") + ".lean", L + ["end Strong4"])
    dirs = []
    for tab, kind in ((P.ent, "E"), (P.leaf, "L")):
        for r, shards in sorted(tab.items()):
            mods = sorted({P.bundle(n) for n, _ in shards})
            what = ("rank %d 엔트리" if kind == "E" else "돌 %d개 T6 단말") % r
            L = head("Dir.%s%d" % (kind, r), "디렉터리: %s 샤드 %d개, 항목 %d개." % (
                what, len(shards), sum(len(c) for _, c in shards)), ["Strong4." + m for m in mods])
            L += ["def %sD%d : Dir :=" % (kind, r), "  " + dirterm([(n, c[0][0]) for n, c in shards]), "", "end Strong4"]
            write("Dir/%s%d.lean" % (kind, r), L)
            dirs.append("Strong4.Dir.%s%d" % (kind, r))
    return sorted(groups), dirs

def entry_stmt(P, r, name):
    return "%s.all (entryCheck %d (Dir.find %s) (Dir.find %s)) = true" % (name, r, P.nextE(r), P.nextL(r))

def entry_pred(P, r):
    return "(fun t => t.all (entryCheck %d (Dir.find %s) (Dir.find %s)) = true)" % (r, P.nextE(r), P.nextL(r))

def gen_proofs(P):
    emods, lmods = {}, {}
    for r, shards in P.ent.items():
        emods[r] = []
        for name, items in shards:
            nw = sum(1 for _, v in items if v)
            L = head("P." + name, "엔트리 샤드 %s (rank %d, %d개: 승 %d / 패 %d) 의 값 인증과 도달 닫힘." % (
                name, r, len(items), nw, len(items) - nw), ["Strong4." + P.bundle(name)] + P.nextImports(r))
            L += ["theorem P%s : %s := by decide +kernel" % (name, entry_stmt(P, r, name)), "", "end Strong4"]
            write("P/%s.lean" % name, L)
            emods[r].append("Strong4.P." + name)
    for n, shards in P.leaf.items():
        lmods[n] = []
        for name, items in shards:
            q = "Q" + name
            names = ["%s.t%03d" % (q, i) for i in range(len(items))]
            nw = sum(1 for _, x in items if x)
            L = head("P." + name, "T6 단말 샤드 %s (돌 %d개, %d개: 선수 승 %d / 패 %d).  단말마다 정리 하나." % (
                name, n, len(items), nw, len(items) - nw), ["Strong4." + P.bundle(name)])
            L += ["namespace %s" % q]
            L += ["theorem t%03d : leafCheck %d %d = true := by decide +kernel" % (i, k, x) for i, (k, x) in enumerate(items)]
            L += ["end %s" % q, "", "theorem P%s : %s.all leafCheck = true :=" % (name, name),
                  "  " + allterm(items, names), "", "end Strong4"]
            write("P/%s.lean" % name, L)
            lmods[n].append("Strong4.P." + name)
    amods = []
    for r, shards in P.ent.items():
        L = head("A.E%d" % r, "rank %d 엔트리 샤드 %d개의 검사를 디렉터리 모양대로 모은다." % (r, len(shards)),
                 ["Strong4.Lemmas", "Strong4.Dir.E%d" % r] + emods[r])
        L += ["theorem AE%d : ED%d.AllP %s :=" % (r, r, entry_pred(P, r)),
              "  " + dirproof(["P" + n for n, _ in shards]), "", "end Strong4"]
        write("A/E%d.lean" % r, L); amods.append("Strong4.A.E%d" % r)
    for n, shards in P.leaf.items():
        L = head("A.L%d" % n, "돌 %d개 T6 단말 샤드 %d개의 검사를 디렉터리 모양대로 모은다." % (n, len(shards)),
                 ["Strong4.Lemmas", "Strong4.Dir.L%d" % n] + lmods[n])
        L += ["theorem AL%d : LD%d.AllP (fun t => t.all leafCheck = true) :=" % (n, n),
              "  " + dirproof(["P" + m for m, _ in shards]), "", "end Strong4"]
        write("A/L%d.lean" % n, L); amods.append("Strong4.A.L%d" % n)
    return emods, lmods, amods

def gen_top(P, amods):
    dirs = ["Strong4.Dir.E%d" % r for r in range(8)] + ["Strong4.Dir.L%d" % n for n in LEAF_RANKS]
    L = head("Table", "강해결의 표와 값 함수.", dirs)
    L += ["/-- 엔트리 표: rank 0..7 의 디렉터리. -/",
          "def E : List Dir := [%s]" % ", ".join("ED%d" % r for r in range(8)),
          "/-- T6 단말 표: 돌 수 0..8 의 디렉터리 (돌 6, 7, 8 개만 비어 있지 않다). -/",
          "def L : List Dir := [%s]" % ", ".join("LD%d" % n if n in LEAF_RANKS else "Dir.empty" for n in range(9)),
          "", "/-- 4x4 NoGo 의 값 함수: 판 B 에서 c 가 둘 차례일 때 c 가 이기면 true.",
          "    활성점이 8개 이하면 T6, 아니면 표 E 에서 정규형 열쇠로 찾는다.  계산 가능하다. -/",
          "def evalBoard : Board → Color → Bool := evalBoardWith (lookupL E)", "", "end Strong4"]
    write("Table.lean", L)
    chain = "EntOK.nil"
    for r in reversed(range(8)):
        chain = "(entOK_cons' (D := %s) (LD := %s) (fun _ => rfl) (fun _ => rfl) AE%d\n    %s)" % (
            P.nextE(r), P.nextL(r), r, chain)
    lchain = "LeafOK.nil"
    for n in reversed(range(9)):
        lchain = "(LeafOK.cons %s %s)" % ("AL%d" % n if n in LEAF_RANKS else "(Dir.empty_allP _)", lchain)
    L = head("Main", "4x4 강해결의 최종 정리.", ["Strong4.Table", "Strong4.Lemmas"] + amods)
    L += ["/-- 표 E 의 모든 엔트리가 값 인증과 도달 닫힘 검사를 통과한다. -/",
          "theorem entOK : EntOK E L 0 E :=", "  " + chain, "",
          "/-- 표 L 의 모든 T6 단말이 T6 평가를 통과한다. -/",
          "theorem leafOK : LeafOK L :=", "  " + lchain, "",
          "/-- 빈 판 (흑 차례) 이 표 E 에 있다. -/",
          "theorem root : (lookupL E 0 (canonKey 0 0 true)).isSome = true := by decide +kernel", "",
          "end Strong4", "",
          "/-- 4x4 NoGo 강해결: 빈 판에서 도달 가능한 모든 국면에서 Strong4.evalBoard 가 승패를 옳게 말한다. -/",
          "theorem nogo4x4_strong_solution : NoGo4.StrongValueCorrect Strong4.evalBoard :=",
          "  NoGo4.strong_of_lists Strong4.entOK Strong4.leafOK Strong4.root", "",
          "/-- 모든 도달 국면의 모든 합법수의 표지: 둔 뒤 상대가 지는 수인 것과 값 함수가 false 인 것은 같다. -/",
          "theorem nogo4x4_strong_move_label {B : NoGo4.Board} {c : NoGo4.Color} {p : NoGo4.Pt}",
          "    (hR : NoGo4.Reachable B c) (hL : NoGo4.Legal B c p) :",
          "    Strong4.evalBoard (NoGo4.place B c p) c.opp = false ↔ NoGo4.Loses (NoGo4.place B c p) c.opp :=",
          "  NoGo4.move_label nogo4x4_strong_solution hR hL", "",
          "/-- 빈 판에서 먼저 두는 흑의 값은 패 (커널이 값 함수를 계산한다). -/",
          "theorem nogo4x4_empty_eval : Strong4.evalBoard NoGo4.emptyBoard NoGo4.Color.black = false := by decide +kernel"]
    write("Main.lean", L)
    names = ["nogo4x4_strong_solution", "nogo4x4_strong_move_label", "nogo4x4_empty_eval",
             "Strong4.entOK", "Strong4.leafOK", "Strong4.root"]
    A = ["/-", "Strong4.Audit -- Stage 2b 최종 감사.", HEAD, "-/", "import Strong4.Main", ""]
    A += ["#check @%s" % n for n in names]
    A += ["#print axioms %s" % n for n in names] + ["#print axioms Strong4.evalBoard", ""]
    A += ["#print Strong4.evalBoard", "#print NoGo4.StrongValueCorrect", "#print NoGo4.Reachable", "",
          "/-- 타입이 정확히 지시된 꼴임을 다시 확인한다 (다르면 여기서 빌드가 실패한다). -/",
          "example : NoGo4.StrongValueCorrect Strong4.evalBoard := nogo4x4_strong_solution",
          "example : Strong4.evalBoard NoGo4.emptyBoard NoGo4.Color.black = false := nogo4x4_empty_eval", ""]
    A += ["/-- 덤: 강해결에서 약해결이 다시 나온다 (빈 판은 도달 가능하고 값이 false). -/",
          "theorem nogo4x4_weak_solution_from_strong' : NoGo4.WeakSolution4x4 :=",
          "  (nogo4x4_strong_solution _ _ NoGo4.Reachable.init).2 nogo4x4_empty_eval"]
    A += ["#print axioms nogo4x4_weak_solution_from_strong'"]
    write("Audit.lean", A)
    open("Strong4.lean", "w", encoding="utf-8", newline="\n").write(
        "-- Stage 2b: 4x4 강해결의 형식 증명.  gen_strong4.py 가 만든 파일.\nimport Strong4.Audit\n")

def main():
    d = sd.Data()
    if os.path.isdir(OUT):
        for sub in ("D", "Dir", "P", "A"):
            shutil.rmtree(os.path.join(OUT, sub), ignore_errors=True)
        for f in ("Table.lean", "Main.lean", "Audit.lean"):
            if os.path.exists(os.path.join(OUT, f)): os.remove(os.path.join(OUT, f))
    P = Plan(d)
    bundles, dirs = gen_data(P)
    emods, lmods, amods = gen_proofs(P)
    gen_top(P, amods)
    os.makedirs("strong4_stages", exist_ok=True)
    def stage(name, mods): open("strong4_stages/%s.txt" % name, "w", newline="\n").write("\n".join(mods) + "\n")
    stage("s1_data", dirs)
    mid = lambda xs: xs[(len(xs) - 1) // 2]
    stage("s2_gate_E7", [mid(emods[7])]); stage("s2_gate_E5", [mid(emods[5])]); stage("s2_gate_L8", [mid(lmods[8])])
    for r in reversed(range(8)): stage("s3_entries_r%d" % r, emods[r] + ["Strong4.A.E%d" % r])
    allleaf = [m for n in reversed(LEAF_RANKS) for m in lmods[n]]
    for i in range(0, len(allleaf), CHUNK): stage("s4_leaves_%02d" % (i // CHUNK + 1), allleaf[i:i + CHUNK])
    stage("s4_leaves_assembly", ["Strong4.A.L%d" % n for n in LEAF_RANKS])
    stage("s5_main", ["Strong4"])
    with open("strong4_shards.txt", "w", newline="\n") as f:
        for tab, kind in ((P.ent, "entry"), (P.leaf, "leaf")):
            for r, shards in sorted(tab.items()):
                for name, items in shards:
                    f.write("%s %d %s %d %d %d %s\n" % (kind, r, name, len(items), items[0][0], items[-1][0], P.bundle(name)))
    ne = sum(len(c) for s in P.ent.values() for _, c in s); nl = sum(len(c) for s in P.leaf.values() for _, c in s)
    print("entries %d in %d shards; leaves %d in %d shards; bundles %d; dirs %d; leaf chunks %d" % (
        ne, sum(len(s) for s in P.ent.values()), nl, sum(len(s) for s in P.leaf.values()), len(bundles), len(dirs),
        -(-len(allleaf) // CHUNK)))
    print({r: len(s) for r, s in P.ent.items()}, {n: len(s) for n, s in P.leaf.items()})
    assert ne == 70036 and nl == 73070

if __name__ == "__main__":
    main()
