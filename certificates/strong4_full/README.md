# Strong solution of 4x4 NoGo: the value of every reachable position

**Claim.** For every position of 4x4 NoGo reachable from the empty board, the outcome (win or loss
of the player to move) is determined; hence the label (winning or losing) of every legal move is
determined.

| Positions | Symmetry classes | Value given by |
|---|---:|---|
| at most eight active vacancies (this includes every position of rank 8 or more) | 658,962 | the strong rule for at most eight active vacancies (Theorem 3.14 of the paper; tag `T6`) |
| at least nine active vacancies ("open"; they occur only at ranks 0-7) | 70,036 | this certificate and its verifier |
| total | 728,998 | |

The numbers 658,962 and 728,998 are counts made with the exhaustive solver.  The certificate and
the verifier deal with the second row.  The certificate was produced with the solver
(`gen_strong4.py`); whether it is correct is decided by the verifier alone, which reads neither the
solver's tables nor any code in `tools/`.  Section 7.3 of the paper gives the soundness argument;
the Lean 4 development in `lean/` proves the same statement formally.

## Files

| File | Role |
|---|---|
| `certificate.txt` | The certificate: 4 comment lines and 70,036 lines, one position per line |
| `verify_strong4.c` | The verifier.  One file of standard C99, no library beyond the C library |
| `verify_output.txt` | Output of the verifier |
| `gen_strong4.py` | Generator (uses the solver's tables); not part of the verification |
| `selftest_t6.c`, `selftest.log` | Comparison of the verifier's implementation of the strong rule with the solver's table |
| `mutation_test.py`, `mutation_output.txt` | Mutation test: twenty-four altered certificates, each of which the verifier must reject |

## Certificate format

```
0 ..../..../..../.... -> L
1 ..../..../..../B... -> W d4
2 ..../..../..../WB.. -> W c2
```

- `<rank> <board> -> W <move>`: the player to move wins; `<move>` is legal, and the opponent loses
  the position after it.
- `<rank> <board> -> L`: the player to move loses; the opponent wins the position after every
  legal move.
- The board is written from row 4 (top) to row 1 (bottom), each row from column a to column d:
  `B` Black, `W` White, `.` vacancy.  The coordinate `a1` is column a, row 1.
- The rank is the number of stones; Black moves at even rank, White at odd rank.
- Every board is the representative of its class under the eight symmetries of the square (the
  image with the smallest base-three code).
- The file lists all positions of rank 0-7 that are reachable from the empty board and have at
  least nine active vacancies.

## What the verifier checks

1. **Strict parsing.** A byte-counted physical-line reader rejects embedded NUL bytes and overlong
   entry lines, consumes comment lines atomically, and handles an unterminated final line
   explicitly; coordinates are exact two-character names `a1`-`d4`; a board that occurs twice is
   rejected.  The C source checks at compile time that `int` is at least 32 bits wide and caps
   physical input lines at 10,000,000.
2. **Completeness.** The verifier enumerates, by legal moves from the empty board, all class
   representatives up to rank 7.  Every one of them with at least nine active vacancies must be in
   the certificate, and every board of the certificate must occur in the enumeration.  The
   enumeration makes no statement about values.
3. **Consistency of each line.** The board is valid, the number of stones equals the rank, the
   numbers of black and white stones fit the side to move, the board is the representative of its
   class, and it has at least nine active vacancies.
4. **Values.** For `W v`: `v` is legal; if the child is in the certificate its line must be `L`,
   otherwise the child must have at most eight active vacancies and be lost for its mover by the
   strong rule.  For `L`: the same for every legal move, with `W` and "won".
5. **Acyclicity.** The rank of a child is the rank plus one, by the number of stones.

The verifier does not search the game tree: the value of a child is either the value written in
the certificate or the value given by the strong rule, and children of children are not inspected.
A child with at least nine active vacancies that is missing from the certificate is an error.

## Results

```
gcc -O2 -std=c99 -Wall -Wextra -pedantic -o verify_strong4 verify_strong4.c
./verify_strong4 certificate.txt
```

| Rank | `W` lines | `L` lines | Reachable classes | open | at most eight active |
|---|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 1 | 1 | 0 |
| 1 | 3 | 0 | 3 | 3 | 0 |
| 2 | 30 | 3 | 33 | 33 | 0 |
| 3 | 111 | 107 | 218 | 218 | 0 |
| 4 | 1,234 | 163 | 1,397 | 1,397 | 0 |
| 5 | 3,295 | 2,083 | 5,378 | 5,378 | 0 |
| 6 | 15,344 | 3,770 | 19,115 | 19,114 | 1 |
| 7 | 28,817 | 15,075 | 45,722 | 43,892 | 1,830 |
| total | 48,834 | 21,202 | 71,867 | 70,036 | 1,831 |

| Item | Value |
|---|---:|
| lines of the certificate | 70,036 |
| reachable open positions missing from the certificate | 0 |
| unreachable lines of the certificate | 0 |
| child edges to a line of the certificate | 77,955 |
| child edges to a leaf decided by the strong rule | 154,960 |
| distinct such leaves (symmetry classes) | 73,070 |
| errors | 0 |

The compilation gives no warning, the run takes about 20 seconds and about 90 MB of memory (two
arrays of 3^16 bytes), and it ends with `RESULT: PASS (0 errors)`; the exit status is 0 exactly
when there is no error.  The empty board is an `L` line: Black, who moves first, loses, in
agreement with `../weak4_white_win/`.

## Auxiliary checks

- **Mutation test** (`python mutation_test.py`, no solver table needed; expects the compiled
  `verify_strong4` in this directory): twenty-four certificates, each altered in one place (losing
  moves, flipped values, deleted lines, invalid, unbalanced, non-representative or closed boards,
  duplicates, malformed lines, a wrong rank, a root entry embedded in an overlong comment, an
  embedded NUL suffix, an overlong entry line, and a malformed unterminated final line), are all
  rejected.  A mutation counts as rejected only if the verifier exits with status 1, prints an
  `ERROR` line and ends with `RESULT: FAIL`; the script exits with status 0 exactly when all 24 are
  rejected.
- **Comparison with the solver** (`selftest_t6.c`, which includes `verify_strong4.c`; needs the
  solver's tables): on all 658,962 symmetry classes of reachable positions with at most eight
  active vacancies, the value computed by the verifier's implementation of the strong rule agrees
  with the solver's table, with no internal inconsistency.  The program checks framing (exact table
  size 3^16 without read errors, integral 8-byte orbit records), decodes ids portably as unsigned
  integers, verifies strictly increasing, valid, balanced, D8-canonical representatives with
  WIN/LOSE table entries, and in default mode requires all 728,998 distinct canonical orbits and
  658,962 eligible orbits (pass `--allow-partial` to test a smaller subset), exiting with status 1
  on any failure, mismatch or internal error.  This is a measurement made with the solver, not part
  of the verification.

## Reproduction

```
gcc -O2 -std=c99 -Wall -Wextra -pedantic -o verify_strong4 verify_strong4.c
./verify_strong4 certificate.txt                 # verification (no solver table)
python mutation_test.py                          # mutation test (no solver table)
python gen_strong4.py                            # regenerates certificate.txt (solver tables)
gcc -O2 -std=c99 -o selftest_t6 selftest_t6.c
./selftest_t6 ../../data/orbits_all.bin ../../data/values_3pow16.bin   # comparison with the solver
```

The solver's tables are not in the repository; the root `README.md` explains how to regenerate
them.  `gen_strong4.py` reproduces `certificate.txt` byte for byte.

## Limitations

- **Trusted base.** The strong rule for at most eight active vacancies and the results it rests
  on; the verifier's code (rules of the game, symmetries, signature, evaluation of the losing
  patterns); and the C compiler.  The Lean 4 proof in `lean/` removes the dependence on this
  verifier.
- **A witness, not a table of moves.** A `W` line names one winning move.  The labels of the other
  moves follow from the values of the children: a move wins exactly when the position after it is
  lost for the opponent.
- **Checked by machine.** The 70,036 lines were checked by the verifier, not read by hand.
