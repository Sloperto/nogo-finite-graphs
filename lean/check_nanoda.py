#!/usr/bin/env python3
"""check_nanoda.py -- verify Weak4 with the independent external Rust kernel nanoda_bin.

Exports `nogo4x4_weak_solution` from the compiled `Weak4` library using `leanexport`
(bundled with the Lean 4.35.0 toolchain) and checks the resulting proof term with
`nanoda_bin` (bundled in the same toolchain), permitting only the three standard axioms
`propext`, `Classical.choice` and `Quot.sound` (`unpermitted_axiom_hard_error = true`).

Usage: python check_nanoda.py
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
TARGET_MODULE = "Weak4"
TARGET_DECL = "nogo4x4_weak_solution"
EXPECTED_LINE = "theorem nogo4x4_weak_solution : NoGo4.WeakSolution4x4 := _"


def find_toolchain_bin(tool_name):
    """Locate a binary bundled in the active Lean toolchain via `lake env which` / `where`."""
    cmd = ["lake", "env", "python3" if shutil.which("python3") else sys.executable, "-c",
           f"import shutil, sys; p = shutil.which({tool_name!r}); print(p or '')"]
    res = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True)
    path = res.stdout.strip().splitlines()[-1] if res.stdout.strip() else ""
    if path and os.path.isfile(path):
        return path
    # Fallback: derive from `lake env lean --print-prefix`
    pr = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=HERE, capture_output=True, text=True)
    if pr.returncode == 0:
        prefix = pr.stdout.strip()
        for cand in (tool_name, tool_name + ".exe"):
            full = os.path.join(prefix, "bin", cand)
            if os.path.isfile(full):
                return full
    return None


def main():
    nanoda = find_toolchain_bin("nanoda_bin")
    if not nanoda:
        print("FAIL: nanoda_bin not found in the active Lean toolchain", file=sys.stderr)
        return 1

    tmp_dir = tempfile.mkdtemp(prefix="nogo4_nanoda_")
    try:
        export_path = os.path.join(tmp_dir, "weak4.export")
        cfg_path = os.path.join(tmp_dir, "nanoda.json")

        t0 = time.time()
        with open(export_path, "wb") as out_f:
            r_exp = subprocess.run(
                ["lake", "env", "leanexport", TARGET_MODULE, "--", TARGET_DECL],
                cwd=HERE,
                stdout=out_f,
                stderr=subprocess.PIPE,
            )
        t_exp = time.time() - t0
        if r_exp.returncode != 0:
            print(f"FAIL: leanexport exited {r_exp.returncode}", file=sys.stderr)
            print(r_exp.stderr.decode("utf-8", errors="replace"), file=sys.stderr)
            return 1
        exp_bytes = os.path.getsize(export_path)
        print(f"leanexport: ok ({exp_bytes:,} bytes, {t_exp:.1f}s)")

        cfg = {
            "export_file_path": export_path.replace("\\", "/"),
            "use_stdin": False,
            "permitted_axioms": ALLOWED_AXIOMS,
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_declars": [TARGET_DECL],
            "pp_to_stdout": True,
            "print_success_message": True,
        }
        with open(cfg_path, "w", encoding="utf-8", newline="\n") as cf:
            json.dump(cfg, cf, indent=2)

        t1 = time.time()
        r_chk = subprocess.run([nanoda, cfg_path], cwd=HERE, capture_output=True, text=True)
        t_chk = time.time() - t1
        if r_chk.stdout:
            print(r_chk.stdout.rstrip())
        if r_chk.stderr:
            print(r_chk.stderr.rstrip(), file=sys.stderr)
        if r_chk.returncode != 0:
            print(f"FAIL: nanoda_bin exited {r_chk.returncode} ({t_chk:.1f}s)", file=sys.stderr)
            return 1
        if EXPECTED_LINE not in r_chk.stdout:
            print(f"FAIL: expected declaration line not found: {EXPECTED_LINE}", file=sys.stderr)
            return 1
        print(f"nanoda_bin: PASS ({t_chk:.1f}s, allowed axioms: {ALLOWED_AXIOMS})")
        return 0
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
