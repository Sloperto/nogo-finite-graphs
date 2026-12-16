# extras/weak4/min836/ - the minimum size of a weak certificate in the format of Section 7.2

This directory holds a lower bound of 836 White decision rows for every certificate in the format
of Section 7.2 of the paper (the format of `certificates/weak4_white_win/`).  Together with the
836-row strategy `../weak4_836_repo_format.txt`, which `verify_weak4.py` accepts, it shows that 836
is the minimum number of decision rows in that format.  The bound concerns only that format: its
White decision rows (one per D8 class), legal moves, the obligation to list every legal Black reply,
and its two kinds of leaves (at most eight active vacancies after a White or Black move, and a mirror
leaf right after a White move).  It says nothing about other certificate languages, other leaf
theorems, byte length or human proof complexity.

Origin: the computation, the weights and `check_minimum.py` were supplied during an AI-assisted
review (GPT-6.3 Astra) of manuscript version 1.1-rc9.  The author checked the argument
and the program line by line and re-ran it; `check_minimum.py` and `weights.json` are kept byte for
byte as supplied.  The bound is a computational result of kind (D): it depends on the values in
`certificates/strong4_full/certificate.txt` (whose hash the program pins) and on the finite checks
the program performs.  It is not part of the Lean development.

| File | SHA-256 |
|---|---|
| `check_minimum.py` | `ed58cfbb91925d519f9bc9dfbc1d5814ac64966a0ecf8f680e2f19b3aca81b6d` |
| `weights.json` | `dd43f659356d9e234ef82a06d7f7d141635a2e22f576b7b766b49d03dcd39763` |
| `checked-output.txt` | `1219f1cc134217f0d138df1228e351ac20c37cdb32a42bfdbf1da22f1de489b8` |

## Running it

From the root of the repository, with Python 3.10 or later, without `-O` (the program refuses to run
under `-O`, since its checks are assertions).  It needs no package and no solver table and takes a
few seconds.

```
python extras/weak4/min836/check_minimum.py . | diff - extras/weak4/min836/checked-output.txt
```

The program reads `certificates/strong4_full/certificate.txt`, checks its SHA-256 and takes the
values of open positions from it.  It implements the rules itself (flood fill), the eight
symmetries of the square, direct minimax for positions with at most eight active vacancies, and an
exact test of every mirror strategy for the three fixed-point-free symmetries; it imports no code of
the repository.

## The argument

For a White decision row `p` (ranks 1, 3, 5) and a legal White move `a` that leaves Black lost, let
`S(p,a)` be the set of canonical White decision rows that the certificate must contain because of
that move: empty if the position after `a` has at most eight active vacancies or is won by a mirror
strategy, and otherwise the canonical classes of all Black replies that leave more than eight active
vacancies.  Moves that do not leave Black lost cannot occur in a valid certificate.  Rows of rank 7
need no further rows, since after White's move at most eight vacancies remain.

1. *Forced rows.*  Starting from the three classes of first Black moves, the program propagates the
   possible rows (union over all moves) and the forced rows (for a forced row, the intersection of
   `S(p,a)` over its winning moves; union over the forced rows).  This gives 3, 30, 120 and 170
   forced rows at ranks 1, 3, 5 and 7: a set `F` of 323 rows that every valid certificate contains.
   The possible rows number 3, 30, 572 and 9,368.
2. *Charges.*  In each of the three cases below, `weights.json` assigns nonnegative integer charges
   `w(p,q)`, in half rows, to pairs of a possible row `p` and a possible child `q` outside `F`
   (missing pairs and charges into `F` are treated as zero).  Put
   `s(p) = min over the winning moves a allowed in that case of sum over q in S(p,a) of w(p,q)`,
   and `s(p) = 0` at rank 7.
   The program checks, for every child `q` with a charge, that the total charge it receives from all
   possible parents is at most `2 + s(q)`.
3. *Counting.*  Fix an accepted file; by soundness each chosen White move `a(p)` wins.  Let `D` be
   the least set containing the three rank-1 classes and closed under `S(p,a(p))` at ranks 1, 3 and
   5, stopping at rank 7 (treating any permitted leaf as closed even if the file chooses to expand
   it).  Every row of `D` occurs in the file, and `F <= D <= possible rows`.  In the case matching
   the file's moves at the two forced rank-3 rows, each `p` in `D` pays at least `s(p)` to rows of
   `D minus F`, so `sum over D of s(p) <= sum over D minus F of (2 + s(q))`, which also holds when
   many parents share a child.  Cancelling gives `2|D| >= 2|F| + sum over F of s(p)`.
4. *Case split.*  Two forced rank-3 rows have exactly two winning moves each, `..../W.../...B/.B..`
   (moves b4 and a1) and `..../B.../B..W/....` (moves a4 and c1).  The program checks this and
   evaluates the bound with separate weights in three cases.

| Move on `..../W.../...B/.B..` | Move on `..../B.../B..W/....` | Bound in half rows | Rows |
|---|---|---:|---:|
| b4 | a4 | 1,688 | 844 |
| b4 | c1 | 1,672 | 836 |
| a1 | either | 1,681 | 841 |

Hence every valid certificate in this format has at least 836 rows.  The 836-row strategy chooses b4
on the first of these rows (`N0006`) and c1 on the second (`N0016`), as the table requires.  The
weights were found with a linear program; the check uses integer arithmetic only, and
floating-point optimality plays no part in it.
