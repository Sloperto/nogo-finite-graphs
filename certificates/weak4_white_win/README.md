# Weak solution of 4x4 NoGo: the second player wins

**Claim.** On the empty 4x4 board with Black to move, White wins.

The claim rests on three things.

| Part | Content | Kind |
|---|---|---|
| `certificate.txt` | A strategy of White: 935 White decision nodes with White's move at each | data |
| `verify_weak4.py` | Checks that the certificate is a closed strategy from the empty board and that every leaf is closed by a theorem | machine check |
| Theorems behind the leaves | Tag `T6`: the strong rule for at most eight active vacancies (Theorem 3.14 of the paper). Tag `T5.2`: pure mirroring on a position without mirror atari in its mirror reachable set (Theorem 5.5) | proved in the paper |

The certificate was produced with the exhaustive solver (`gen_weak4.py`).  Whether it is correct is
decided by the verifier alone, and the verifier reads neither the solver's tables nor any code in
`tools/`.  Section 7.2 of the paper gives the soundness argument; the Lean 4 development in `lean/`
proves the same statement formally.

## Files

| File | Role |
|---|---|
| `certificate.txt` | The certificate: 8 comment lines and 935 node lines |
| `verify_weak4.py` | The verifier.  One file, standard library only |
| `verify_output.txt` | Output of the verifier |
| `gen_weak4.py` | Generator (uses the solver's tables and `tools/`); not part of the verification |
| `selftest_against_oracle.py`, `selftest.log` | Comparison of the verifier's implementation of the two leaf rules with the solver's table |
| `mutation_test.py`, `mutation_output.txt` | Mutation test: fifteen altered certificates, each of which the verifier must reject |

## Certificate format

```
N0005 r3 ..../B.../...W/.B.. -> c1 | a1>N0034 a2>N0035 b2>N0036 ...
N0217 r7 ..../W.../.BWB/WB.B -> c3 | T6
N0101 r5 ..../B..B/W..W/B... -> d4 | T5.2:rot180
```

A line reads `name rank board -> White's move | continuation`.

- The board is written from row 4 (top) to row 1 (bottom), each row from column a to column d:
  `B` Black, `W` White, `.` vacancy.  The coordinate `a1` is column a, row 1.  The rank is the
  number of stones.
- Every board is the representative of its class under the eight symmetries of the square (the
  image with the smallest base-three code).
- The continuation is one of three things.
  - `T6`: the position right after White's move has at most eight active vacancies, and Black, to
    move, loses by the strong rule.
  - `T5.2:<sigma>`: the position right after White's move is antisymmetric under the involution
    `sigma`, and no mirror atari occurs in its mirror reachable set.
  - `point>target ...`: *all* legal replies of Black with their targets.  A target is the name of
    the next White decision node, or `T6` (after the reply there are at most eight active vacancies
    and White, to move, wins).

## What the verifier checks

1. **Root.** After every legal first move of Black on the empty board, the position is a rank-1
   node of the certificate.
2. **Every node.** The line has no embedded NUL byte; node names and boards are unique; coordinates
   are exact two-character names `a1`-`d4`; the board is valid, White is to move, and the board is
   the representative of its class.  White's move is legal.  The list of replies has no duplicate
   keys and equals the set of Black's legal moves.  The board after each reply equals, up to
   symmetry, the board of the target node, or is a `T6` leaf.
3. **Acyclicity.** Along every edge from node to node the rank grows by exactly 2.
4. **Leaves.** For `T6` the verifier builds the signature of the position and evaluates the losing
   patterns level by level, after checking that there are at most eight active vacancies.  For
   `T5.2` it checks antisymmetry and enumerates the mirror reachable set.

The verifier does not search the game tree, does not try other moves, and does not create nodes
that are not in the certificate.

## Results

```
python verify_weak4.py certificate.txt
```

| Item | Value |
|---|---:|
| White decision nodes | 935 |
| by rank | rank 1: 3, rank 3: 30, rank 5: 182, rank 7: 720 |
| closed by `T6` right after White's move | 720 |
| closed by `T5.2` right after White's move | 12 |
| nodes with a list of replies | 203 |
| reply edges to a node | 1,983 |
| reply edges to a `T6` leaf | 32 |
| `T6` evaluations (distinct boards) | 632 |
| `T5.2` evaluations | 12 |
| nodes not referenced | 0 |
| errors | 0 |

The run takes about 15 seconds and ends with `result: PASS (0 errors)`; the exit status is 0 exactly
when there is no error.

## Auxiliary checks

- **Mutation test** (`python mutation_test.py`, no solver table needed): fifteen certificates, each
  altered in one place (a losing move, a move on an occupied point, a deleted node, an omitted
  reply, a swapped target, false leaf claims, a deleted root child, an altered rank, a malformed
  coordinate suffix, a conflicting duplicate reply key, a duplicate node name, an embedded NUL
  byte, and an invalid UTF-8 byte `0xff`), are all rejected.  A mutation counts as rejected only if
  the verifier exits with status 1, prints an `error:` line and ends with `result: FAIL (`; the
  script exits with status 0 exactly when all fifteen are rejected.  A file that is not valid
  UTF-8 is reported as an ordinary format error, without a Python traceback.
- **Comparison with the solver** (`python selftest_against_oracle.py 12`, needs the solver's
  tables): sampling every twelfth record of `orbits_all.bin` (60,750 of 728,998 records) before
  filtering to at most eight active vacancies yields 54,932 positions, on all of which the `T6`
  value agrees with the table; among the sampled records, there are 137 antisymmetric
  board-involution pairs on 134 distinct boards, 44 mirror wins on 44 distinct boards, and no
  contradiction to the table.  The script checks framing (a table of exact size 3^16, integral
  8-byte orbit records, in-range ids) and in default mode verifies the canonical SHA-256 digests of
  both `values_3pow16.bin` and `orbits_all.bin` (plus the exact 54,932 / 137 on 134 / 44 on 44
  counts at step 12; pass `--allow-partial` to test a smaller subset), exiting with status 1 on any
  failure, mismatch or contradiction.  This is a measurement made with the solver, not part of the
  verification.

## Reproduction

```
python verify_weak4.py certificate.txt    # verification (no solver table)
python mutation_test.py                   # mutation test (no solver table)
python gen_weak4.py                       # regenerates certificate.txt (solver tables, tools/)
python selftest_against_oracle.py 12      # comparison with the solver (solver tables)
```

The solver's tables are not in the repository; the root `README.md` explains how to regenerate
them.  `gen_weak4.py` reproduces `certificate.txt` byte for byte.

## Limitations

- **Trusted base.** The theorems behind the two leaf rules; the verifier's code (rules of the game,
  signature, evaluation of the losing patterns, mirror reachable set, symmetries); and the Python
  interpreter.  The Lean 4 proof in `lean/` removes the dependence on this verifier.
- **Not minimal.** The number 935 comes from a heuristic strategy.  A strategy with 836 decision
  nodes is in `extras/weak4/`.
- **Weak solution only.** The certificate gives the value of the empty board and one winning
  strategy of White, and says nothing about positions outside this strategy.  The strong solution
  is in `../strong4_full/`.
