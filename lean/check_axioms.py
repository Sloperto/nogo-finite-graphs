#!/usr/bin/env python3
"""check_axioms.py -- asks Lean for the type and the axioms of the final theorems.

Writes a small Lean file that imports the given module, runs `#check` and `#print axioms` on the
given theorems, and emits a kernel-checked `example` pinning the expected type of every audited
theorem (by default, unrecognized theorem names fail unless `--allow-unpinned` is passed).  Runs it
with `lake env lean`, prints Lean's output unchanged, and checks that every theorem has its pinned
type and depends on no axiom outside

    propext, Classical.choice, Quot.sound

(the three axioms of Lean's standard logic).  In particular the output must not mention sorryAx,
Lean.ofReduceBool or Lean.trustCompiler.  The module must have been built before.

Usage:
    python check_axioms.py Weak4 nogo4x4_weak_solution
    python check_axioms.py Strong4 nogo4x4_strong_solution nogo4x4_strong_move_label nogo4x4_empty_eval

Exit status 0 if every theorem passes, 1 otherwise.
"""
import os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_TYPES = {
    "nogo4x4_weak_solution": "NoGo4.WeakSolution4x4",
    "nogo4x4_strong_solution": "NoGo4.StrongValueCorrect Strong4.evalBoard",
    "nogo4x4_strong_move_label": (
        "forall (B : NoGo4.Board) (c : NoGo4.Color) (p : NoGo4.Pt), "
        "NoGo4.Reachable B c -> NoGo4.Legal B c p -> "
        "(Strong4.evalBoard (NoGo4.place B c p) c.opp = false <-> "
        "NoGo4.Loses (NoGo4.place B c p) c.opp)"
    ),
    "nogo4x4_empty_eval": "Strong4.evalBoard NoGo4.emptyBoard NoGo4.Color.black = false",
    "nogo4x4_weak_solution_from_strong'": "NoGo4.WeakSolution4x4",
    "NoGo4.wins_not_loses": (
        "forall (B : NoGo4.Board) (c : NoGo4.Color), "
        "NoGo4.Wins B c -> NoGo4.Loses B c -> False"
    ),
    "NoGo4.value_iff": (
        "forall (val : NoGo4.Board -> NoGo4.Color -> Bool), "
        "NoGo4.StrongValueCorrect val -> "
        "forall (B : NoGo4.Board) (c : NoGo4.Color), "
        "NoGo4.Reachable B c -> (val B c = true <-> NoGo4.Wins B c)"
    ),
}


def main():
    args = sys.argv[1:]
    allow_unpinned = False
    if "--allow-unpinned" in args:
        allow_unpinned = True
        args = [a for a in args if a != "--allow-unpinned"]
    if len(args) < 2:
        print(__doc__); return 2
    module, theorems = args[0], args[1:]
    unpinned = [t for t in theorems if t not in EXPECTED_TYPES]
    if unpinned and not allow_unpinned:
        print("FAIL: unpinned theorem name(s): %s (add to EXPECTED_TYPES or pass --allow-unpinned)" % ", ".join(unpinned))
        return 1
    env = dict(os.environ)
    elan_bin = os.path.join(env.get("ELAN_HOME", os.path.join(os.path.expanduser("~"), ".elan")), "bin")
    if os.path.isdir(elan_bin):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    lines = ["import %s\n" % module]
    for t in theorems:
        lines.append("#check @%s\n" % t)
        if t in EXPECTED_TYPES:
            lines.append("example : %s := @%s\n" % (EXPECTED_TYPES[t], t))
        lines.append("#print axioms %s\n" % t)
    src = "".join(lines)
    fd, path = tempfile.mkstemp(suffix=".lean", prefix="check_axioms_")
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write(src)
        lake = shutil.which("lake", path=env.get("PATH"))
        if lake is None:
            sys.exit("command not found: lake (set ELAN_HOME, or put lake on PATH)")
        r = subprocess.run([lake, "env", "lean", path], cwd=HERE, env=env, capture_output=True,
                           text=True, encoding="utf-8", errors="replace")
    finally:
        os.remove(path)
    out = r.stdout.replace(path + ":", "")
    print(out, end="" if out.endswith("\n") else "\n")
    if r.stderr.strip(): print(r.stderr.rstrip(), file=sys.stderr)
    ok = r.returncode == 0
    if not ok: print("lean exited with status %d" % r.returncode)
    text = " ".join(out.split())          # Lean wraps long lines
    for t in theorems:
        m = re.search(r"'%s' depends on axioms: \[([^\]]*)\]" % re.escape(t), text)
        if m:
            used = {a.strip() for a in m.group(1).split(",") if a.strip()}
        elif re.search(r"'%s' does not depend on any axioms" % re.escape(t), text):
            used = set()
        else:
            print("FAIL %s: no axiom report in Lean's output" % t); ok = False; continue
        extra = sorted(used - ALLOWED)
        if extra:
            print("FAIL %s: depends on %s" % (t, ", ".join(extra))); ok = False
        else:
            note = " (type pinned)" if t in EXPECTED_TYPES else ""
            print("ok   %s: axioms %s%s" % (t, "[" + ", ".join(sorted(used)) + "]", note))
    for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
        if bad in out:
            print("FAIL: Lean's output mentions %s" % bad); ok = False
    print("result:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
