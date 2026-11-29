# NoGo on finite graphs

Companion repository of the paper

> Sang-Seok Lee, *NoGo on finite graphs: active-vacancy reduction, bounded-horizon endgames,
> and certified solutions of the 4x4 board*.

It contains the certificates and verifiers of the weak and the strong solution of 4x4 NoGo, the
Lean 4 formal proofs of both solutions, the solver and diagnostic scripts behind the computational
observations, and the working sources of the hand-proved theorems.

## Contents

| Directory | Contents |
|---|---|
| `certificates/weak4_white_win/` | Weak solution (the second player wins): certificate (935 White decision nodes), verifier `verify_weak4.py`, generator, mutation test |
| `certificates/strong4_full/` | Strong solution: certificate (70,036 entries, one per symmetry class of open positions), verifier `verify_strong4.c`, generator, mutation test |
| `lean/` | Lean 4 development: specification (`NoGo4/Spec.lean`, `NoGo4/StrongSpec.lean`, 111 lines), formalised theory `NoGo4/`, weak solution `Weak4/`, strong solution `Strong4/`, build scripts and build reports |
| `tools/` | Exhaustive 4x4 solver (`oracle4.c`) and the diagnostic scripts behind Section 6 of the paper |
| `theorems/` | Working sources and self-checks of the hand-proved theorems (labels T1-T8; Appendix B of the paper relates them to the statements of the paper) |
| `reports/` | Diagnostic reports R01-R06 behind Section 6 of the paper |
| `paper/` | LaTeX source of the paper (`main.tex`), from tag `v1.0` on |

The working documents in `theorems/`, `reports/`, `tools/README.md`, the `README.md` files in
`certificates/`, the build reports in `lean/` and the comments in the source files are written in
Korean.  They are kept as they were written during the project, and three things follow from that.

- They refer to material that is not part of this repository: internal ledger files
  (`PROTOCOL.md`, an internal `README.md` with numbered sections), the directories `docs/`,
  `references/` and `data/`, build logs in `lean/budget_logs/`, and compiled executables.  In
  particular, the source of the seven-vacancy rule called Theta_7 and the review note with the
  boundary example of the paper (Example 3.11) are not included.
- Some statements in them are superseded by later work.  For example,
  `certificates/strong4_full/README.md` predates the Lean formalisation and says that it has not
  been carried out; `tools/README.md` contains a table of an intermediate working state.
- A few later checks reported in the paper were made with separate scripts that are not in this
  repository: some of the mirroring counts of Computational Observation 6.3(2) (among them
  24,708 / 21,080 / 3,628 / 1,200), the strategy with 836 decision nodes, the local check of the
  strong certificate, and the 5x5 counts and labels of Section 8.

The paper is self-contained and does not depend on these documents.

## Verifying the certificates

The verifiers need a Python 3 interpreter and a C99 compiler, and nothing else.

```
cd certificates/weak4_white_win
python verify_weak4.py certificate.txt

cd ../strong4_full
gcc -O2 -std=c99 -Wall -Wextra -pedantic \
    -o verify_strong4 verify_strong4.c
./verify_strong4 certificate.txt
```

Both programs print statistics and a final line reporting the number of errors (0 errors for the
files of this repository).  Each run takes about 15 seconds.  The runs reported in the paper used
Python 3.11 and GCC 13.2.

The verifiers and the mutation tests (`mutation_test.py` in each directory) read neither the
solver's table of values nor any code in `tools/`.  The generators (`gen_weak4.py`,
`gen_strong4.py`) and the comparisons with the solver do need the solver's tables.

### File hashes (SHA-256)

These are the files to which the certified claims of the paper refer (Appendix C of the paper).
They use LF line endings.  `.gitattributes` disables line-ending conversion for the whole
repository, so that a checkout on any system has exactly these bytes.

| File | SHA-256 |
|---|---|
| `certificates/weak4_white_win/certificate.txt` | `2a24bdfdcb2eaa0f0c070b9d2f2b9b67de6b4f6b2c3325fc56b20534e01066d1` |
| `certificates/weak4_white_win/verify_weak4.py` | `c908b09f92cc760509cec063b7932113f270a59880871150b7465913ce461aa0` |
| `certificates/strong4_full/certificate.txt` | `75157c5f64d664d7420dc07efecf7b9bfd131b4d0d952e767d61327406c44b58` |
| `certificates/strong4_full/verify_strong4.c` | `5e7d775edf4b27943f210fc041d931a57f44fe008843094df4711bdc0f406cf6` |

## Building the Lean proofs

The formal proofs need Lean 4.35.0 with Lake 5.0.0 (the file `lean/lean-toolchain` fixes the
version) and no other package; Mathlib is not used.  The sources in `Weak4/` and `Strong4/` are
part of the repository.  They are generated, except the hand-written `Strong4/Lemmas.lean`;
`gen_weak4.py` and `gen_strong4.py` in `lean/` regenerate the generated files from the
certificates.

The script `run_budget.py` (Python 3 with `psutil`, written for Windows) runs a build with
`LEAN_NUM_THREADS=1`, records the memory of the whole process tree and stops the build above a
fixed limit.  The script `build_strong4.sh` builds the strong solution stage by stage under it.
Both scripts contain the path of the Lean installation on the author's machine
(`D:\TOOLS\elan`): `run_budget.py` in the constants `ELAN_HOME` and `ELAN_BIN` (lines 30-31),
which it uses regardless of the environment, and `build_strong4.sh` in its line 5.  Change both
to the local installation before using the scripts.

```
cd lean
python run_budget.py --tag weak -- lake build NoGo4 Weak4
./build_strong4.sh s1_data
./build_strong4.sh s3_entries_r7 s3_entries_r6 s3_entries_r5 \
    s3_entries_r4 s3_entries_r3 s3_entries_r2 s3_entries_r1 \
    s3_entries_r0
./build_strong4.sh s4_leaves_01 s4_leaves_02 s4_leaves_03 \
    s4_leaves_04 s4_leaves_05 s4_leaves_assembly
./build_strong4.sh s5_main
```

The scripts write the output of each build to `lean/budget_logs/`; the `#check` and
`#print axioms` output quoted in the paper is written by the last stage to
`lean/budget_logs/s2b_s5_main.stdout.txt`.  An interrupted build is resumed by running the same
command again.  On the author's machine the weak solution took about 2.3 minutes with a peak
memory of about 450 MB, and the strong solution about 2 hours 35 minutes with a peak memory of
about 1.13 GB.  The reports `STAGE0_BUDGET.md` and `STAGE1A_REPORT.md` to `STAGE2B_REPORT.md` in
`lean/` record the measurements.

The budget scripts are not needed for the proofs themselves.  With Lean on the path,
`lake build NoGo4 Weak4` in `lean/` builds the weak solution, and
`lake build $(cat strong4_stages/<stage>.txt)` builds the modules of one stage of the strong
solution.

## Solver tables are not included

The exhaustive solver writes large tables to a directory `data/` (for instance
`values_3pow16.bin`, 41 MB).  These tables are not part of the repository.  They are needed only
by the generators, the comparisons with the solver and the diagnostic scripts, and can be
regenerated with `tools/oracle4.c`:

```
mkdir data
gcc -O2 -o oracle4 tools/oracle4.c
./oracle4 --table data/values_3pow16.bin
./oracle4 --dump data/orbits_all.bin 16
./oracle4 --dump data/orbits_rank_le8.bin 8
```

The verifiers `verify_weak4.py` and `verify_strong4.c`, the mutation tests `mutation_test.py` and
the Lean 4 formal proofs run without them.  The mutation test of the strong certificate expects
the compiled `verify_strong4` next to it.

## Licence and AI tool disclosure

The contents of this repository are released under the MIT License (see `LICENSE`).

AI systems (Codex (GPT-6 Astra), Claude Code (Claude Opus 5.5 and Fable 5.2), Antigravity
(Gemini 4 Neon) and ChatGPT (GPT-6 Pro)) were used as research, programming, formalisation,
drafting and review tools, as described in the Acknowledgements of the paper; none of them is an
author.  The author directed the work, carried out the final verification and takes full
responsibility for the entire content.
