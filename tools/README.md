# tools/ - exhaustive solver and diagnostic scripts

Everything in this directory is an *oracle diagnostic*: it computes or measures, and nothing here is
cited as a proof.  The verifiers in `certificates/` and the Lean proofs in `lean/` read none of this
code and none of the tables it produces.

The scripts were written for the diagnostic reports R01-R06 of the project, which are summarised in
Section 6 of the paper; the reports themselves (in Korean) are archived at the Git tag
`v1.0-artifacts`.  Labels such as T2, T5.1, T6, T7, T8 are working labels of the hand-proved
theorems; Appendix B of the paper relates them to its statements.

## Solver

`oracle4.c` - exhaustive retrograde solver of 4x4 NoGo (Black moves first; no capture, no suicide,
no pass; a player without a legal move loses).  Coordinates: `a1` = column a-d, row 1-4.

```
gcc -O2 -Wall -Wextra -o oracle4 oracle4.c
./oracle4                              # full run: R=5820817 W=3823582 L=1997235 root=LOSE
./oracle4 Ba3 Wa1 Bb1 Wa2 Ba4          # checks the move sequence, prints the value of the position and of every legal move
./oracle4 --table ../data/values_3pow16.bin   # table of 3^16 bytes: 0 unreachable, 1 WIN, 2 LOSE (side to move)
./oracle4 --dump ../data/orbits_all.bin 16    # D8 class representatives of the reachable positions of rank <= 16
./oracle4 --dump ../data/orbits_rank_le8.bin 8
```

A move token is exactly three characters `[BW][a-d][1-4]`; anything else (for example `Wb3BAD`) is
rejected with exit status 1, as are an illegal move, a move out of turn, an invalid `MAXRANK`
(outside `0..16` or non-numeric, such as `oops`) and a failed file operation.
The position id of a board is `sum b[p] * 3^p` over `p = 4*(row-1) + (column index)`, with `b[p]` = 0
vacant, 1 Black, 2 White.  The table file holds one byte per id.  A dump file consists of 8-byte
records, one per D8 class: bytes 0-3 the smallest id of the class as a **little-endian unsigned
32-bit integer** (written byte by byte, independent of the host), byte 4 the rank, byte 5 the code
(1 WIN, 2 LOSE with a legal move, 3 LOSE without), byte 6 the class size, and byte 7 = 1 if the mover
has a move after which the opponent has none.  The Python readers (`struct.unpack_from("<iBBBB", ...)`)
use the same layout.

Most scripts below expect these tables in a directory `data/` at the root of the repository (see
"Solver tables are not included" in the root `README.md`).  The tables are not part of the repository.

## Scripts

| File | What it does |
|---|---|
| `diag_lowrank.py` | Terrain of the positions of rank <= 8: coverage by the available rules, classes under the reductions R and R+, profiles of components and private points |
| `check_rplus.py` | Check of T2 on all ranks: monotonicity of permanent illegality, legality test, update formula, value conflicts between R+ classes |
| `lowrank_clues.py` | Structure of mirror replies at ranks 1-4 |
| `probe_sufficient.py` | Search for one-directional sufficient conditions of counting type |
| `check_sig8.py` | Sufficiency test of the signature Sigma8+ (false records of size <= 4; <= 3 for comparison) |
| `gate8.c`, `mk4x4.py`, `mkgeneral.py`, `agg_gate8.py` | Solver of the R+ placement game on arbitrary finite simple graphs: comparison with exhaustive physical search and with realisation gadgets, closed-form tests, level profiles; input generators and an aggregator |
| `t6check.c` | The closed-form chain of T6 (bottom-up set computation on Sigma8+) against the true values (table of `oracle4`, or exhaustive physical search) at every level: validity, values, labels of all moves, early termination, fixed points; two mutations |
| `probe_mirror.py` | Positions invariant under 180-degree rotation with colour swap: test of the mirror strategy |
| `mirror_symmetric.py` | All symmetric positions: is a mirror reply illegal only at a mirror atari; success of the mirror strategy |
| `mirror_depth.py`, `mirror_exc_geom.py` | "Mirroring with exceptions" up to a horizon (H9 / H9A3 / H8): number and geometry of the exceptions.  `mirror_depth.py` is also the table reader used by other scripts and by the certificate generators |
| `check_mirror_lemma.py` | Exhaustive check of the mirror lemma T5.1 for the 180-degree rotation and the two axis reflections |
| `check_t7.py` | Checks of T7 on arbitrary graphs: copy swap on H + H, illegal mirror replies versus mirror / centre ataris (3x3 exhaustive, 5x5 random, random graphs with one fixed point), centre mirroring on 3x3 |
| `r04_pairing.py` | Mirroring with one-swap re-pairing; test of cutting at mirror ataris |
| `r04_dominance.py`, `r04_split.py` | Equivalent and dominated moves, and the share of disjoint sums, at rank <= 8 |
| `r05_features.py`, `r05_trees.py` | 51 static features of the rank-8 classes; shallow decision trees and coverage by pure leaves |
| `r05_kernel.py`, `r05_kernel_mirror.py`, `r05_kernel_seed.py` | Size of a White winning strategy DAG from the empty board, with terminals closed by the hand-proved rules and merging by D8 / R+ classes.  `r05_kernel_mirror.py` supplies the strategy of the weak certificate |
| `r06solve.c` | Solver of the abstract placement game on generalised data (free support graphs), \|A\| <= 16: monotonicity under blocker changes, values of arbitrary data, pure mirror strategy |
| `r06_common.py`, `r06_classes.py`, `r06_poset.py` | Canonical forms and automorphisms of the keys (S_black, S_white, T_black, T_white, mover); comparison pairs, antichains and lowering of the winner's blockers |
| `r06_sym.py` | Colour-swap involutions of the residual positions, pure mirroring, symmetry through T8 |
| `r06_templates.py` | Partial-placement templates on the residual positions of rank 5-7: purity, greedy cover, control with shuffled values |
| `r06_kernel_nodes.py`, `r06_kernel.py` | Rank-7 White decision positions of the strategy DAG and their compression by T8 and templates |

## Reproducing Section 6 (Table 2 and Observations 6.1-6.4)

Run the commands below from `tools/`.  Python scripts use Python 3 with the standard library, except
`r05_features.py` in its full rank-8 mode (requires `numpy`; `--pair` needs only the standard
library) and `r05_trees.py` (requires `numpy` and `scikit-learn`); the
manuscript's numbers for the decision trees were rechecked with Python 3.11.4, NumPy 2.4.4 and
scikit-learn 1.6.1.  Most scripts read fixed paths under `../data/` and must be run in the order
given, because later scripts read files written by earlier ones.  Note that `set -eo pipefail`
catches file, framing and runtime errors; scientific agreement is established by checking the
printed denominators and zero mismatch/violation counters for the unmodified algorithms.

### Solver tables

```
set -eo pipefail
mkdir -p ../data
gcc -O2 -Wall -Wextra -o oracle4 oracle4.c
./oracle4                                       # R=5820817 W=3823582 L=1997235 root=LOSE
./oracle4 --table ../data/values_3pow16.bin
./oracle4 --dump ../data/orbits_all.bin 16      # orbits dumped: 728998
./oracle4 --dump ../data/orbits_rank_le8.bin 8
```

### Evaluator check and blocker experiments (Obs. 6.2, Table 2 rows 10-11, Section 6.3)

```
set -eo pipefail
gcc -O2 -o t6check t6check.c
gcc -O2 -o r06solve r06solve.c
python3 mk4x4.py ../data/orbits_all.bin > ../data/g4x4.txt
./t6check ../data/values_3pow16.bin 1 < ../data/g4x4.txt
./r06solve 3 < ../data/g4x4.txt > ../data/r06_solve_4x4.out
python3 r06_classes.py
python3 r06_poset.py
```

Expected: `g4x4.txt` has one line for each of the 728,998 classes; `t6check` reads them, evaluates
the 658,962 classes with at most eight active vacancies (5,262,976 positions) with no root
mismatch, and its mutant with blockers of size at most three is wrong at the root on 186 classes;
`r06solve` writes 728,998 lines (`monotonicity_violations=0` on its standard error);
`r06_poset.py` matches every class of `r06_classes.pkl` to exactly one solver line (it stops with an
error on a missing or duplicate key) and reports, on the 557,841 open positions (70,036 classes,
59,986 keys), that the winner survives emptying the winner's blockers on 406,491 positions, and
that the best prediction from the key alone (both support graphs, both safe sets and the mover;
majority value per key) is correct on 537,741 of 557,841 positions (96.40%), with 2,109 of the 59,986
keys mixed and 20,100 positions in the minority.  `t6check` exits with status 1 if the table cannot
be opened or is not exactly 3^16 bytes, if a `G` line arrives without a table, or if no instance was
read; pass `-` instead of the table for input consisting of `E` lines only.

### Other rows of Table 2 and Observations 6.1-6.4

```
python3 diag_lowrank.py                  # Table 1, Obs. 6.1, Table 2 rows 1, 2 (liberty sets of all groups), 3, 4
python3 r04_split.py                     # Table 2 row 2 (decomposition by blockers: 852 / 1,339,905)
python3 r04_dominance.py                 # Table 2 rows 5-7 (isomorphic moves, dominance, equal legal sets)
python3 probe_sufficient.py              # Table 2 row 8 (27 one-sided counting candidates; ceiling 8,600 + 937)
python3 r05_features.py --pair           # Section 6.3 rank-6 colliding pair (43099 vs 43177; stdlib only)
python3 r05_features.py && python3 r05_trees.py   # Table 2 row 9 (rank-8 decision trees)
python3 check_rplus.py                   # Obs. 6.2 (R+ quotient on all 728,998 classes)
python3 check_sig8.py                    # Obs. 6.2 (signature with and without size-four blockers: 423,938 classes)
python3 r06_sym.py                       # Table 2 row 12 (checks Gamma, cap=200 vs max=3, and geometric half-turns)
python3 r06_templates.py                 # Table 2 row 13 (needs r06_classes.pkl; prints 1-decimal percentages)
python3 r06_kernel_nodes.py && python3 r06_kernel.py   # Obs. 6.4 (720 rank-7 nodes -> 57 templates + 394 singletons)
python3 probe_mirror.py                  # Obs. 6.3
python3 mirror_symmetric.py              # Obs. 6.3
python3 check_mirror_lemma.py            # Obs. 6.2 (mirror lemma on the three fixed-point-free involutions)
python3 r04_pairing.py                   # Obs. 6.3 (195 / 137 distinct (board, last move) exception orbits)
```

Notes on individual scripts:

- `diag_lowrank.py` uses historical `v1.0` keys in `../data/diag_lowrank.json`: `resid_*` covers the
  1,339,681 rank-<=8 positions outside the historical `v1.0` union and `covered_*` the remaining 224
  (together 1,339,905); summing `resid_*` and `covered_*` and thresholding the active count at 9
  yields the 557,841 open positions of Table 1, and `reductions.Rplus` gives the R+ quotient.
- `r05_trees.py` fits trees on all 96,242 rank-8 classes (all rank-8 positions are closed) with the
  class sizes as sample weights; "pure leaf" coverage is measured on these training data, and the
  cross-validation is fivefold, stratified by outcome (`StratifiedKFold(5, shuffle=True,
  random_state=0)`).
- `r06_templates.py` runs the greedy selection for at most 2,000 picks and records the coverage at
  1, 5, 20, 100, 500 and 2,000 picks (reporting `greedy_cover_pct_1dp` directly from
  `greedy_cover_positions / universe_positions` so no double rounding occurs: 20/100/500 picks give
  4.5/12.2/28.3% actual vs 0.5/1.8/8.0% control); the fields `picks_until_exhausted` and
  `cover_when_exhausted` describe this capped run, not an exhausted search.  The control is a single
  random permutation (`random.Random(6)`) of the value labels among the classes of each rank, which
  keeps the number of classes with each value but not their position weights; the ratios between
  actual and control coverage are descriptive.
- `r06_kernel.py` prints two blocks.  `H8` uses the 720 rank-7 nodes of the 935-node weak certificate;
  Observation 6.4 reports its entry `templates_small(stones<=5, windows<=9)` (57 templates covering
  at least two nodes, 394 left single).  `ADOPTED` is the 741-position kernel of the R05 report
  named in the script header.
- `r06_sym.py` verifies `orbits_all.bin` framing and SHA-256 plus full coverage of all 70,036 open
  representatives (557,841 positions) in default mode (pass `--allow-partial` for a non-empty
  subset), checks that `swap_involutions` never hits its search cap (`cap=200`, observed maximum 3),
  directly verifies `Gamma`-preservation on every non-geometric full-symmetry match, checks every
  successful mirror involution against the actual induced geometric half-turn permutation, checks
  solver exit status and binary output tokens, and writes `../data/r06_sym.json` only after all
  guards (including zero contradictions) pass.
- The rank-6 pair of Section 6.3, `..../.W../B.WB/BW..` and `..../.W../W.WB/BB..`, has position
  ids 43099 and 43177 (lines 9573 and 9583 of `certificates/strong4_full/certificate.txt`); run
  `python3 -O r05_features.py --pair` (stdlib only) to verify directly that both share the same legal
  mask (64,812; all 10 vacancies legal for both colours) and identical 51-entry feature vectors.

### Random general-graph instances (Obs. 6.2)

The general-graph counts of Observation 6.2 use instances from `mkgeneral.py`.  The historical
recipes (tag `v1.0-artifacts`: `reports/R03_gate_mirror_20261125.md`,
`theorems/T6_NoGo8plus/T6_selfcheck.md`, `reports/R06_harness_residual_20261125.md`) are:

```
set -eo pipefail
gcc -O2 -o gate8 gate8.c
./gate8 1 < ../data/g4x4.txt > ../data/gate8_4x4.out
(for s in 11 12 13 14; do python3 mkgeneral.py $s 50000; done) > ../data/gen_200k.txt
./gate8 1 < ../data/gen_200k.txt > ../data/gate8_general.out
python3 agg_gate8.py ../data/gate8_4x4.out ../data/gate8_general.out > ../data/gate8_summary.json
python3 mkgeneral.py 21 30000 tight > ../data/gen_tight30k.txt
./t6check - 1 < ../data/gen_200k.txt   > ../data/t6check_general.json
./t6check - 1 < ../data/gen_tight30k.txt > ../data/t6check_tight.json
python3 mkgeneral.py 31 60000 big > ../data/gen_big60k.txt
./r06solve 3 < ../data/gen_200k.txt   > ../data/r06_solve_gen.out
./r06solve 3 < ../data/gen_big60k.txt > ../data/r06_solve_big.out
python3 check_t7.py                      # Section 5: copy swap and centre mirroring on random graphs, 3x3 and 5x5 grids
```

`gate8` writes in column 12 the result of the realisation lemma of Section 2 (gadget graph with at most one frozen vacancy): a positive value, `0` (not
run), `-1` (too many vertices for the gadget graph, skipped), `-2` (the gadget position is invalid)
or `-3` (it has the wrong frozen or active set).  `agg_gate8.py` counts the codes separately and
exits with status 1 if `-2` or `-3` occurs or an input file is empty; the archived outputs contain
only positive values (703,140 and 200,000 instances).

## Relation to the certificates

- `certificates/weak4_white_win/gen_weak4.py` (certificate generator) uses `r05_kernel_mirror.py`,
  `mirror_depth.py` and the table of values.  The verifier `verify_weak4.py` in the same directory
  reads no code of `tools/` and no table.
- `certificates/strong4_full/gen_strong4.py` (certificate generator) and `selftest_t6.c` (self-check)
  use the table of values and `orbits_all.bin`.  The verifier `verify_strong4.c` does not.
