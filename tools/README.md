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
./oracle4 --table data/values_3pow16.bin   # table of 3^16 bytes: 0 unreachable, 1 WIN, 2 LOSE (side to move)
./oracle4 --dump data/orbits_all.bin 16    # D8 class representatives of the reachable positions of rank <= 16
./oracle4 --dump data/orbits_rank_le8.bin 8
```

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

Run the commands below from `tools/` after generating `../data/values_3pow16.bin`,
`../data/orbits_all.bin` and `../data/orbits_rank_le8.bin` with `oracle4` (see above).  Python
scripts use Python 3 with the standard library, except `r05_features.py` (requires `numpy`) and
`r05_trees.py` (requires `numpy` and `scikit-learn`).

```
# Table 1, Obs. 6.1, Table 2 rows 1-4 (frozen vacancies, liberty-set splits, terminals, R+ quotient)
python diag_lowrank.py
python r04_split.py                     # Table 2 row 2 (blocker-based splits: 852 / 1,339,905)
python r04_dominance.py                 # Table 2 rows 5-7 (isomorphic moves, dominance, equal legal sets)
python probe_sufficient.py              # Table 2 row 8 (27 one-sided counting candidates; 8,600/937 ceiling)
python r05_features.py && python r05_trees.py   # Table 2 row 9 (rank-8 51-feature decision trees)

# Table 2 rows 10-13 and Obs. 6.4 (compile r06solve in tools/ first; run in dependency order)
gcc -O2 -Wall -Wextra -o r06solve r06solve.c
python check_rplus.py                   # Obs. 6.2 (R+ quotient on all 728,998 orbits)
python check_sig8.py                    # Obs. 6.2 (Sigma8+ 4-cutoff vs 3-cutoff: 423,938 classes)
gcc -O2 -Wall -Wextra -o t6check t6check.c
python mk4x4.py | ./t6check 1           # Obs. 6.2 (658,962 classes; mutant 1 gives 186 root failures)
python r06_classes.py                   # writes ../data/r06_classes.pkl (prerequisite for poset/sym/templates)
python r06_poset.py                     # Table 2 rows 10-11 (reads ../data/r06_solve_4x4.out from r06solve; see v1.0-artifacts R06 report)
python r06_sym.py                       # Table 2 row 12 (search cap=200; max 3 candidates observed)
python r06_templates.py                 # Table 2 row 13 (single within-rank random shuffle control)
python r06_kernel_nodes.py && python r06_kernel.py   # Obs. 6.4 (720 rank-7 nodes -> 57 templates + 394 singletons)

# Obs. 6.2 blocker-monotonicity trials (8,388,728 total = 513,180 natural + 7,875,548 synthetic)
# Pass numeric 3 to r06solve on the 4x4, general and big inputs (see v1.0-artifacts R06 report).
# Obs. 6.3 mirroring counts and horizon-9 policies:
python probe_mirror.py
python mirror_symmetric.py
python check_mirror_lemma.py
python r04_pairing.py                   # 195 / 137 distinct (board, last move) exception orbits
```

## Relation to the certificates

- `certificates/weak4_white_win/gen_weak4.py` (certificate generator) uses `r05_kernel_mirror.py`,
  `mirror_depth.py` and the table of values.  The verifier `verify_weak4.py` in the same directory
  reads no code of `tools/` and no table.
- `certificates/strong4_full/gen_strong4.py` (certificate generator) and `selftest_t6.c` (self-check)
  use the table of values and `orbits_all.bin`.  The verifier `verify_strong4.c` does not.
