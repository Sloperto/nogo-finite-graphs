# NoGo on finite graphs

[![verify](https://github.com/Sloperto/nogo-finite-graphs/actions/workflows/verify.yml/badge.svg)](https://github.com/Sloperto/nogo-finite-graphs/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25543734.svg)](https://doi.org/10.5281/zenodo.25543734)

Companion repository of the paper

> Sang-Seok Lee ([ORCID 0009-0005-0922-4689](https://orcid.org/0009-0005-0922-4689)), *NoGo on
> finite graphs: active-vacancy reduction, bounded-horizon endgames, and certified solutions of the
> 4x4 board*.

Archival snapshot of release v1.1 on Zenodo: <https://doi.org/10.5281/zenodo.25543734>.

It contains the certificates and verifiers of the weak and the strong solution of 4x4 NoGo, the
Lean 4 formal proofs of both solutions, the solver and diagnostic scripts behind the computational
observations, and a few auxiliary checks.

## Contents

| Directory | Contents |
|---|---|
| `certificates/weak4_white_win/` | Weak solution (the second player wins): certificate (935 White decision nodes), verifier `verify_weak4.py`, generator, mutation test |
| `certificates/strong4_full/` | Strong solution: certificate (70,036 entries, one per symmetry class of open positions), verifier `verify_strong4.c`, generator, mutation test |
| `lean/` | Lean 4 package `nogo4`: specification (`NoGo4/Spec.lean`, `NoGo4/StrongSpec.lean`, 111 lines), formalised theory `NoGo4/`, weak solution `Weak4/`, strong solution `Strong4/`, generators and build scripts |
| `tools/` | Exhaustive 4x4 solver (`oracle4.c`) and the diagnostic scripts behind Section 6 of the paper |
| `extras/` | Auxiliary checks: 5x5 labels and census, a weak strategy with 836 nodes and a check that 836 is the minimum in the certificate format, local coverage of the strong certificate, two small examples |
| `paper/` | LaTeX source of the paper (`main.tex`) |
| `.github/workflows/verify.yml` | Continuous integration: certificates, hashes, Lean build of the weak solution, audits |

The two subdirectories of `certificates/`, and `tools/` and `extras/`, each have a `README.md` of
their own.  The Lean package is described below.

### Release v1.1 and earlier tags

Release v1.1 (tag `v1.1-artifacts`) is in English throughout, and its Lean package contains only
what the two proofs need.

- Up to tag `v1.0.1` the comments of the sources, the `README.md` files of the subdirectories and
  the headers of the certificates were in Korean.  They were translated for v1.1.  No statement
  checked by a verifier or by Lean changed: the data lines of both certificates are byte for byte
  those of v1.0, and in the Lean sources only comments changed.  The certificate and verifier files
  changed relative to v1.0 (comment lines, messages, compiler-warning fixes, and the verifier
  parser hardening on `main`), so their hashes differ from those of v1.0; the current SHA-256 hashes
  of the certificates, verifiers and Lean specification files are listed below.
- The working documents of the project, which are in Korean, are not part of v1.1: the working
  sources of the hand-proved theorems (`theorems/`), the diagnostic reports R01-R06 (`reports/`),
  and the build reports, benchmarks and development scripts of the Lean package.  They are
  preserved at the Git tag `v1.0-artifacts`.
- `paper/main.tex` is the source of release v1.1 of the paper.  Both plain-text certificates
  (`certificate.txt`) and all 676 `.lean` source files are byte for byte those of tag
  `v1.1-artifacts` (commit `0ad711e397a1`); the hardened verifiers (`verify_weak4.py`,
  `verify_strong4.c`), expanded mutation tests, documentation, CI workflow and Lean audit scripts
  are pinned at tag `v1.1` and archived permanently on Zenodo at
  <https://doi.org/10.5281/zenodo.25543734> (Appendix A of the paper).

## Verifying the certificates

The verifiers need a Python 3 interpreter and a C99 compiler with at least 32-bit `int`, and
nothing else.

```
cd certificates/weak4_white_win
python verify_weak4.py certificate.txt

cd ../strong4_full
gcc -O2 -std=c99 -Wall -Wextra -pedantic -o verify_strong4 verify_strong4.c
./verify_strong4 certificate.txt
```

Both programs print statistics and a final line reporting the number of errors (0 errors for the
files of this repository); the exit status is 0 exactly when there is no error.  The runs take
about 14 and 17 seconds.  The runs for this release used Python 3.11 and GCC 13.2; the continuous
integration repeats them with the compiler of the current Ubuntu image.

The verifiers and the mutation tests (`mutation_test.py` in each directory) read neither the
solver's table of values nor any code in `tools/`.  The generators (`gen_weak4.py`,
`gen_strong4.py`) and the comparisons with the solver do need the solver's tables.  Both generators
reproduce the certificates byte for byte.  For the solver comparisons see
`certificates/strong4_full/README.md` (all 658,962 eligible orbits across all 728,998 distinct
canonical orbits) and `certificates/weak4_white_win/README.md` (at stride 12: 54,932 eligible boards
for `T6`, and 137 antisymmetric board-involution pairs on 134 boards including 44 mirror wins on 44
boards across the 60,750 sampled records; both checks are optional and not run in default CI).

### File hashes (SHA-256), release v1.1

These are the certificates, hardened verifiers and Lean specification files of the certified claims
of the paper.  They use LF line endings.  `.gitattributes` disables line-ending conversion for the
whole repository, so that a checkout on any system has exactly these bytes.

| File | Lines | SHA-256 |
|---|---:|---|
| `certificates/weak4_white_win/certificate.txt` | 943 | `45f6229a975e9b477b2727b000e33a91e7340ea1dc7b8a4ae14fe56b0a99e073` |
| `certificates/weak4_white_win/verify_weak4.py` | 434 | `7248b199013ce010a6162cc3646ac5af762c851dc78179f6e54fc0c595a8af66` |
| `certificates/strong4_full/certificate.txt` | 70,040 | `56d8b51259add5b58aa99d026132417ea80b6d011dda89316d973a2f52edf370` |
| `certificates/strong4_full/verify_strong4.c` | 467 | `23733d76ac191b820815dfa40e1c8d892f8dee3268c48dbf41984d3c97becb84` |
| `lean/NoGo4/Spec.lean` | 85 | `5d94c6790066ec51f0fe3ea5e60fcb7887a15487c5e7627ed343ad6d50d420c9` |
| `lean/NoGo4/StrongSpec.lean` | 26 | `198ec84a5caa6677fe898693a904fa3f080a1c2526e1664401b4b4da6523dbe3` |

The weak certificate has 8 comment lines and 935 data lines, the strong certificate 4 comment lines
and 70,036 data lines.

## Building the Lean proofs

The formal proofs need Lean 4.35.0 with Lake 5.0.0 (the file `lean/lean-toolchain` fixes the
version) and no other package; Mathlib is not used.  The package has three libraries.

| Library | Content | Files |
|---|---|---:|
| `NoGo4` | Specification, formalised theory and soundness theorems (hand-written) | 23 files in `NoGo4/`, 5,079 lines |
| `Weak4` | Weak solution, theorem `nogo4x4_weak_solution : NoGo4.WeakSolution4x4` | 21 generated files in `Weak4/` |
| `Strong4` | Strong solution, theorems `nogo4x4_strong_solution`, `nogo4x4_strong_move_label`, `nogo4x4_empty_eval` | 628 generated files in `Strong4/` and the hand-written `Strong4/Lemmas.lean` |

The statements are fixed by the specification: `NoGo4/Spec.lean` (85 lines) for the weak solution
and `NoGo4/StrongSpec.lean` (26 lines) in addition for the strong solution.  The generated sources
are part of the repository; `gen_weak4.py` and `gen_strong4.py` in `lean/` regenerate them from the
certificates with identical output.

**Weak solution.** With Lean on the path (for instance installed by
[elan](https://github.com/leanprover/elan)):

```
cd lean
lake build                      # default targets NoGo4 and Weak4
lake env leanchecker --fresh Weak4   # fresh replay by the same kernel from scratch
python check_nanoda.py          # independent external Rust kernel check (nanoda_bin)
python check_axioms.py Weak4 nogo4x4_weak_solution
lake build NoGo4.StrongSound
python check_axioms.py NoGo4.StrongSound NoGo4.wins_not_loses NoGo4.value_iff
python audit_tokens.py --selftest
python audit_tokens.py
```

**Strong solution.** `lake build Strong4` builds everything.  The build is long, so the repository
also provides it in stages, under a script that limits and records the memory:

```
cd lean
python run_budget.py --tag weak -- lake build NoGo4 Weak4
./build_strong4.sh s1_data
./build_strong4.sh s3_entries_r7 s3_entries_r6 s3_entries_r5 s3_entries_r4 \
    s3_entries_r3 s3_entries_r2 s3_entries_r1 s3_entries_r0
./build_strong4.sh s4_leaves_01 s4_leaves_02 s4_leaves_03 s4_leaves_04 \
    s4_leaves_05 s4_leaves_assembly
./build_strong4.sh s5_main
lake env leanchecker --fresh Strong4
python check_axioms.py Strong4 nogo4x4_strong_solution nogo4x4_strong_move_label \
    nogo4x4_empty_eval "nogo4x4_weak_solution_from_strong'" NoGo4.wins_not_loses NoGo4.value_iff
```

- `run_budget.py` runs a command with `LEAN_NUM_THREADS=1`, records the resident memory of the
  whole process tree in `lean/budget_logs/`, and stops the build above a fixed limit (11,264 MiB).  It
  runs on Windows, Linux and macOS: with the Python package `psutil` if it is installed, otherwise
  through `/proc` on Linux and `ps` on other POSIX systems (on Windows `psutil` is required).
- `build_strong4.sh` builds the modules listed in `strong4_stages/<stage>.txt` under
  `run_budget.py`.  An interrupted build is resumed by running the same command again.
- Both take the Lean installation from the environment variable `ELAN_HOME` (default `~/.elan`);
  `build_strong4.sh` takes the Python interpreter from `PYTHON` (default `python3`, then
  `python`).
- `check_axioms.py` prints Lean's `#check` and `#print axioms` output for the given theorems,
  verifies the pinned types of the seven audited theorems via kernel-checked `example` declarations
  (failing by default on unrecognised theorem names unless `--allow-unpinned` is passed),
  and fails unless the axioms are among `propext`, `Classical.choice`, `Quot.sound`.
  `audit_tokens.py` is a literal source scan across the Lean files for the 13 tokens `sorry`,
  `sorryAx`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`,
  `trustCompiler`, `ofReduceBool`, `skipKernelTC` and `noncomputable`, complementing `#print axioms`
  and failing unless there is no occurrence outside comments.
- `lake env leanchecker --fresh MODULE` replays eligible declarations from the imported environment
  of `MODULE` (Lean core included) in a fresh instance of the same C++ kernel without trusting the
  compiled `.olean` files (it skips `unsafe` and `partial` constants and admits axioms as axioms,
  while `audit_tokens.py` confirms none of these appears in the project sources).
  Without `--fresh` it replays only the declarations of the named module itself, which for the
  library roots is almost nothing.
- `check_nanoda.py` exports `nogo4x4_weak_solution` with `leanexport` (v3.1.0) and verifies the
  resulting proof term (9,817 declarations, 25.6 MiB) with the independent Rust typechecker
  `nanoda_bin` (v0.4.19, distributed with the Lean 4.35.0 toolchain), permitting only `propext`,
  `Classical.choice` and `Quot.sound`.
- `NoGo4.wins_not_loses` (no position is both won and lost for the player to move) and
  `NoGo4.value_iff` in `NoGo4/StrongSound.lean` justify reading `StrongValueCorrect` as "the value
  function is correct"; `#print axioms` reports that they depend on no axiom.

Measurements of the build of release v1.1 from a clean state (Lean 4.35.0, Lake 5.0.0, Windows 10,
`LEAN_NUM_THREADS=1`):

| Build | Time | Peak memory of the process tree |
|---|---:|---:|
| `NoGo4` and `Weak4` | 164 s | 446 MiB |
| `Strong4`: `s1_data` | 142 s | 694 MiB |
| `Strong4`: `s2_gate_E7`, `s2_gate_E5`, `s2_gate_L8` (optional early checks) | 45 s | 917 MiB |
| `Strong4`: `s3_entries_r7` to `s3_entries_r0` | 1,021 s | 1,127 MiB |
| `Strong4`: `s4_leaves_01` to `s4_leaves_05`, `s4_leaves_assembly` | 8,394 s | 1,037 MiB |
| `Strong4`: `s5_main` | 5 s | 404 MiB |
| `Strong4`, total | 9,608 s (2 h 40 min; rounded, exact sum 9,607.8 s) | 1,127 MiB |

Memory and sizes on disk are in MiB (2^20 bytes): the built `lean/` directory takes 521.3 MiB, of which
12.1 MiB are Lean sources and 363.3 MiB compiled `.olean` files; the directory
`lean/.lake/build/lib/lean` (with the intermediate `.ilean` and `.trace` files) takes 403.1 MiB
(423 MB).  `check_axioms.py` reports
`[propext, Classical.choice, Quot.sound]` for `nogo4x4_weak_solution`, `nogo4x4_strong_solution`,
`nogo4x4_strong_move_label` and `nogo4x4_weak_solution_from_strong'`, and `[propext]` for
`nogo4x4_empty_eval`.  The token audit finds no
occurrence outside comments (one in the raw text: the word "axiom" in a comment).  The kernel replay
`lake env leanchecker --fresh Weak4` takes about 4 minutes 20 seconds on the same machine.

## Continuous integration

`.github/workflows/verify.yml` runs on every push to `main` and on pull requests.

- `certificates-and-hygiene`: no Hangul in tracked files; the six SHA-256 hashes and line counts
  above; both verifiers (the weak one also under `python3 -O`) and all 39 mutation tests (15 weak,
  24 strong); the minimality check of the 836-node strategy; regeneration of `Weak4/`
  and `Strong4/` from the certificates with a clean-tree check; `verify_strong4.c` and
  `tools/oracle4.c` compile without warnings; the solver's result for the empty board, bad-`MAXRANK`
  rejection, and the Section 6.3 `-O` diagnostic regressions (`tools/r05_features.py --pair` and
  `tools/r06_sym.py` empty-input guard).
- `lean-weak4-and-audit`: `lake build NoGo4 Weak4 NoGo4.StrongSound` with the toolchain of
  `lean/lean-toolchain` (logging tool versions and binary SHA-256 digests), the fresh C++ kernel
  replay `lake env leanchecker --fresh Weak4`, the independent external Rust kernel check
  `python3 check_nanoda.py` (`nanoda_bin`), the pinned-type and axiom checks of
  `nogo4x4_weak_solution` and of `NoGo4.wins_not_loses` and `NoGo4.value_iff`, the 13-token audit
  (including `--selftest` comment-boundary regression tests),
  and the SHA-256 hashes and line counts of the specification files.
- `lean-strong4` (opt-in manual job only, `workflow_dispatch` with `build_strong4=true`):
  the full build of `Strong4`, the kernel replay `lake env leanchecker --fresh Strong4`, the
  pinned-type and axiom checks of its theorems and of `NoGo4.wins_not_loses` and `NoGo4.value_iff`,
  and the 13-token audit (`audit_tokens.py --selftest` and `audit_tokens.py`).
  Run 47501247582 of this job (commit `eeb08ea9601b`, 5 December 2026, `ubuntu-latest`) passed:
  the build took 54 minutes 13 seconds and `lake env leanchecker --fresh Strong4` 1 hour 58 minutes
  14 seconds (2 hours 52 minutes 37 seconds for the whole job).

## Solver tables are not included

The exhaustive solver writes large tables to a directory `data/` (for instance
`values_3pow16.bin`, 41 MiB).  These tables are not part of the repository.  They are needed only
by the generators, the comparisons with the solver and the diagnostic scripts, and can be
regenerated in less than a minute with `tools/oracle4.c`:

```
mkdir data
gcc -O2 -o oracle4 tools/oracle4.c
./oracle4 --table data/values_3pow16.bin
./oracle4 --dump data/orbits_all.bin 16
./oracle4 --dump data/orbits_rank_le8.bin 8
```

The verifiers `verify_weak4.py` and `verify_strong4.c`, the mutation tests `mutation_test.py` and
the Lean 4 formal proofs run without them.  The mutation test of the strong certificate expects
the compiled `verify_strong4` next to it.  `tools/README.md` gives the commands, in dependency
order, that reproduce Section 6 of the paper from these tables, with the expected counts.

## Licence and AI tool disclosure

The contents of this repository are released under the MIT License (see `LICENSE`).

AI systems (Codex (GPT-6 Astra and GPT-6.3 Astra), Claude Code (Claude Opus 5.5 and Fable 5.2),
Antigravity (Gemini 4 Neon) and ChatGPT (GPT-6 Pro)) were used as research, programming,
formalisation, drafting and review tools, as described in the Declarations of the paper; none of
them is an author.  The author directed the work, carried out the final verification and takes full
responsibility for the entire content.
