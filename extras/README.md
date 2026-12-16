# extras/ - auxiliary checks

Separate programs and data behind a few later statements of the paper.  Except for `weak4/min836/`,
they were written during a separate AI-assisted review session on an earlier draft (manuscript
version 0.7), and the notes in this directory cite the numbering of that draft.  `weak4/min836/`
was supplied during an AI-assisted review (GPT-6.3 Astra) of manuscript version 1.1-rc9 (see its
`README.md`).  The files are kept as they were written; the
correspondence between the v0.7 references appearing in the `.txt` notes and release v1.1 is:

| Note file | Reference in v0.7 note | Release v1.1 equivalent |
|---|---|---|
| `5x5-README.txt` | Proposition 5.15; open question (5a) | Proposition 5.15; Open Problem 5(a) and Computational Observation 6.6 |
| `rank-five-notes.txt` | Section 8(4); Remark 2.11 | Open Problem 4 and Computational Observation 6.5; Remark 2.11 |
| `coverage4-notes.txt` | Section 7.3 (S2); Corollary 2.4(3); Remark 2.11; Claim; Proposition 7.3 | Section 7.3 (S2); Corollary 2.4(3); Remark 2.11; Lemma 7.3; Proposition 7.4 |
| `weak4/README.txt` | Section 7.2; Definition 3.9; Corollary 3.15 | Section 7.2 and Computational Observation 6.4; Definition 3.9; Corollary 3.15 |

Nothing here is part of the certified claims.  The verifiers in `certificates/` and the Lean proofs
in `lean/` read none of these files, and the hashes in the root `README.md` do not cover them.

All programs are self-contained: C++17 or C++20 and Python 3, standard library only.

| Subject | Files | What it gives |
|---|---|---|
| **5x5 early deviation** (Section 6.4 of the paper) | `5x5-README.txt`, `5x5-labels.tsv`, `bitboard.cpp`, `reference.cpp` | Labels (win / loss / illegal) of all 25 points after the 6-, 7- and 8-ply prefixes of the line c3 c2 c4 d4 b2 b4 d2 c5 on the 5x5 board.  Two independent exhaustive searches, with different board representations, caches and move orders, give the same labels |
| **5x5 rank-five census** (Section 6.4) | `rank-five-notes.txt`, `rank-five.cpp`, `rank-five-symmetry.cpp`, `rank-five-sample.cpp`, `rank-five-counts.tsv`, `rank-five-fixed.tsv` | Number of reachable 5x5 boards of rank at most 16 with at most eight active vacancies: 5,213,572,444 labelled boards in 651,716,001 symmetry classes.  A full enumerator, a check of the fixed-point counts through Burnside's lemma, and a randomised comparison of the census formulas with direct flood fill |
| **836-node weak witness** (Section 6) | `weak4/README.txt`, `weak4/verify.cpp`, `weak4/witness.txt`, `weak4/weak4_836_repo_format.txt` | A winning strategy of White on the 4x4 board with 836 decision nodes (3, 30, 179, 624 at ranks 1, 3, 5, 7), smaller than the 935 nodes of `certificates/weak4_white_win/`, with its own checker.  `weak4_836_repo_format.txt` is the same strategy in the format of `certificates/weak4_white_win/` (the same strategy in two encodings: four integers per row for `verify.cpp`, the syntax of Section 7.2 for `verify_weak4.py`), and `verify_weak4.py` accepts it |
| **836 is the minimum** (Section 7.2) | `weak4/min836/README.md`, `weak4/min836/check_minimum.py`, `weak4/min836/weights.json`, `weak4/min836/checked-output.txt` | A lower bound of 836 decision rows for every certificate in the format of Section 7.2 (323 forced rows, integer charges, three cases 844 / 836 / 841); with the 836-row strategy, 836 is the minimum in that format |
| **Local coverage of the strong certificate** (Section 7.3) | `coverage4-notes.txt`, `coverage4.cpp` | A local replacement for the completeness check of the strong certificate: a row for the empty board, and for every row and every legal move a successor that is listed or has at most eight active vacancies.  Counts: 26,144 rows of rank 0-6 with 260,661 legal successors, 253,333 listed and 7,328 closed |
| **4x4 census** (Section 6) | `census4.cpp`, `census4-output.txt` | Independent recount of the 4x4 game: 5,820,817 reachable positions, 728,998 symmetry classes, 70,036 open classes; and the mirroring counts 24,708 / 21,080 |
| **Boundary monotonicity** (Section 4.4) | `boundary_monotonicity.py` | The four-point example of monotonicity across a safe boundary: adding one edge to Black's support graph keeps every common valid placement at least as good for Black, and changes the empty placement from a loss to a win for Black |
| **Mirror blocker** (Section 5.4) | `first_mirror_blocker.py` | The smallest ply at which the central half-turn reply is blocked on odd grids, by breadth-first enumeration: ply 6 on 3x3, 3x5, 3x7 and ply 8 on 5x5, 5x7, 7x7 |

## Running the checks

```
cd extras

# 836-node witness (well under a second)
c++ -std=c++17 -O2 weak4/verify.cpp -o verify
./verify weak4/witness.txt
./verify weak4/witness.txt --cross-check
python ../certificates/weak4_white_win/verify_weak4.py weak4/weak4_836_repo_format.txt

# lower bound 836 for the format of Section 7.2 (a few seconds; from the repository root)
cd .. && python extras/weak4/min836/check_minimum.py . | diff - extras/weak4/min836/checked-output.txt && cd extras

# four-point example and mirror blocker (a few seconds)
python boundary_monotonicity.py
python first_mirror_blocker.py

# 4x4 census and local coverage (a few seconds each)
c++ -std=c++20 -O3 census4.cpp -o census4
./census4 | diff - census4-output.txt
c++ -std=c++20 -O2 coverage4.cpp -o coverage4
./coverage4
./coverage4 ../certificates/strong4_full/certificate.txt

# 5x5 census: the two cheap checks (a few seconds each)
c++ -std=c++17 -O3 rank-five-symmetry.cpp -o rank-five-symmetry
./rank-five-symmetry
c++ -std=c++17 -O3 rank-five-sample.cpp -o rank-five-sample
./rank-five-sample
```

`5x5-README.txt` gives the commands for the 5x5 labels (about two minutes in all), and
`rank-five-notes.txt` those for the full enumerator `rank-five.cpp`, which is the only long run in
this directory.

Expected output: `./verify` prints `Verified 836 reachable White decision rows.` followed by the
counts; `boundary_monotonicity.py` prints `8 common valid placements; both turns checked (16
states).` and the outcome from the empty placement; `first_mirror_blocker.py` prints one line per
grid with the ply.  Each program stops with a non-zero status or a failed assertion if a check
fails.

## Status of these runs for release v1.1

All eight C++ files compile without a warning under `g++ -Wall -Wextra` (GCC 13.2).  The following
were run again for this release and agree with the recorded files: the witness checker in both
modes, `verify_weak4.py` on `weak4_836_repo_format.txt` (836 nodes, 0 errors), the two Python
scripts, `census4` (identical to `census4-output.txt`), `coverage4` in both modes (the table of
`coverage4-notes.txt`), `rank-five-symmetry` (the values of `rank-five-fixed.tsv`),
`rank-five-sample`, the 5x5 labels with both programs (identical to `5x5-labels.tsv`), and
`weak4/min836/check_minimum.py` (identical to `checked-output.txt`).  The full
enumerator `rank-five.cpp` was compiled but not run again; `rank-five-counts.tsv` is its recorded
output.
