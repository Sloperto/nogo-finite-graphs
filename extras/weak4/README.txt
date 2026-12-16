[Historical v0.7 note: the remark below that the minimum number of rows remains open is
superseded for the Section 7.2 certificate format by extras/weak4/min836/ (minimum 836).]

A smaller White strategy witness for 4 × 4 NoGo

The supplied file has 836 reachable decision rows under square symmetries.
The counts at ranks 1, 3, 5 and 7 are 3, 30, 179 and 624. This gives an
upper bound in the strategy model of §7.2. The witness in v0.7 uses 935
rows. The search here chooses one winning White move per reached position
and favors choices that share many future decision nodes. Both witnesses
use the eight-active-vacancy cutoff and fixed-point-free mirroring leaves.
The minimum number of rows remains open.

Verify from this directory with a C++17 compiler:

    c++ -std=c++17 -O2 verify.cpp -o verify
    ./verify witness.txt
    ./verify witness.txt --cross-check

Beginning with every possible first Black stone, the checker verifies
White's selected moves and follows every legal Black response. It evaluates
endgame leaves by building the support graphs, safe sets and small blockers
of Definition 3.9 from the board, checking (V1) and (V2), then evaluating
losing patterns in the order of Corollary 3.15. The optional --cross-check
compares each leaf outcome to a separate move-by-move minimax evaluation
using direct flood-fill legality. For a mirror leaf it checks every legal
Black move and its prescribed reply under the symmetry, through exhaustion.
The checker rejects missing rows, duplicate rows and unused rows.

Both modes accept this witness. Of the 836 rows, 624 end immediately after
White's move at endgame leaves, 11 end at mirror leaves and 201 branch.
There are 62 additional edges from Black replies to endgame leaves. These
are edge incidences and may repeat a position.

Each file row gives four decimal integers: the Black and White occupancy
masks, the chosen point (0 to 15), and a leaf tag (0 = branch, 1 = bounded
endgame, 12 = half-turn, 14 and 16 = axial reflections). Bit 0 is a1, bit 1
is b1 and bit 4 is a2. The representative minimizes the ternary board code
with empty=0, Black=1, White=2 and a1 least significant. The reader can
reconstruct every Black reply directly from the board. This review witness
has its own serialization and verifier. The original Lean proof and its
935-row certificate continue to be the ones documented in v0.7.
