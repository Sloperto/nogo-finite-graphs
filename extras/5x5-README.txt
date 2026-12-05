5 x 5 NoGo, Proposition 5.15 and open question (5a) of v0.7

The line from the empty board is c3 c2 c4 d4 b2 b4 d2 c5, Black first.
Move c3 is the centre. Columns increase from a to e and rows from 1 to 5.
The line lists a move by each player in turn. A six-ply prefix therefore
ends with White on b4 and leaves Black to play.

5x5-labels.tsv contains one row per candidate point. Each column is the
result of a fresh search from the corresponding prefix. Labels refer to
the player making the candidate move: "win" means that player can force a
win, "loss" means the opponent can force a win, and "illegal" includes
occupied points. A player with no legal move loses; there is no pass.

The bitboard program checks liberties of the moved group and adjacent
enemy groups, and caches complete ordered pairs of colour masks. The
reference program tests every group after a placement, uses fixed Black
and White labels, and caches the base-three encoding of the entire board.
From a prefix reached by alternating moves from empty, stone counts
determine the side to play. The two programs visit children in opposite
orders. Both use the finite normal-play recursion: a position wins exactly
when some legal child loses. Every move increases the stone count by one.

To reproduce in this directory using a C++17 compiler and a POSIX shell:

    c++ -O3 -std=c++17 bitboard.cpp -o /tmp/nogo-bitboard
    c++ -O3 -std=c++17 reference.cpp -o /tmp/nogo-reference
    set -- c3 c2 c4 d4 b2 b4
    for ply in 6 7 8; do
        /tmp/nogo-bitboard "$@" > "/tmp/nogo-bit-$ply.txt"
        /tmp/nogo-reference "$@" > "/tmp/nogo-ref-$ply.txt"
        cmp "/tmp/nogo-bit-$ply.txt" "/tmp/nogo-ref-$ply.txt" || exit 1
        awk -v c="$((ply-4))" 'NR>1 {print $1, $c}' 5x5-labels.tsv |
            cmp - "/tmp/nogo-bit-$ply.txt" || exit 1
        case "$ply" in 6) set -- "$@" d2 ;; 7) set -- "$@" c5 ;; esac
    done

The reference's unbounded cache trades memory for simplicity. The
bitboard cache is fixed at 64 MiB. Both reproduce the same position
labels without opening books or symmetry reductions.
