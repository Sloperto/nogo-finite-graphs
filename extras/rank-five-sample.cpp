// Compare the production tests against direct legality on an unrestricted
// deterministic sample. Build in the same directory as the two census files.
#define main census_entry_point
#include "rank-five.cpp"
#undef main
#define main symmetry_entry_point
#include "rank-five-symmetry.cpp"
#undef main
#include <algorithm>
#include <cstdlib>
#include <numeric>
#include <random>

// The source of the exact legality comparison is the scalar Grid::valid.
int scalar_active_count(const Grid &grid, Board board) {
    if (!grid.valid(board)) return -1;
    int active = 0;
    for (int site = 0; site < 25; ++site) {
        if (board[site]) continue;
        board[site] = 1;
        bool legal = grid.valid(board);
        if (!legal) {
            board[site] = 2;
            legal = grid.valid(board);
        }
        board[site] = 0;
        active += legal;
    }
    return active;
}

int main() {
    std::mt19937 rng(20261128);
    Grid grid;
    std::array<int, 25> order;
    std::iota(order.begin(), order.end(), 0);
    std::cout << "rank tested qualifying\n";
    for (int rank = 0; rank <= 16; ++rank) {
        unsigned qualifying = 0;
        for (int sample = 0; sample < 50000; ++sample) {
            std::shuffle(order.begin(), order.end(), rng);
            Mask black = 0, white = 0;
            Board board{};
            for (int i = 0; i < rank; ++i) {
                const Mask bit = Mask(1) << order[i];
                if (i % 2 == 0) black |= bit;
                else white |= bit;
                board[order[i]] = 1 + i % 2;
            }
            const int exact = scalar_active_count(grid, board);
            if (active_count(black, white) != exact) std::abort();
            if (exact < 0 || exact > 8) continue;
            ++qualifying;
            const Mask occupied = black | white, empty = all ^ occupied;
            Mask weak = 0;
            if (count(possible_frozen(occupied, weak)) < 17 - rank) std::abort();
            const Mask strong = occupied ^ weak, immediate = neighbours(empty) & empty;
            const Mask legal_b = (immediate | neighbours(strong & black)) & ~neighbours(weak & white);
            const Mask legal_w = (immediate | neighbours(strong & white)) & ~neighbours(weak & black);
            if (count(empty & (legal_b | legal_w)) > 8) std::abort();
        }
        std::cout << rank << " 50000 " << qualifying << '\n';
    }
    return 0;
}
