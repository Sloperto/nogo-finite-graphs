// g++ -std=c++17 -O3 rank-five.cpp -o rank-five && ./rank-five
// Pass two ranks to enumerate that interval, e.g. ./rank-five 14 15.
// On BMI2 processors, add -march=native to speed up the colouring loop.
// Coordinates a1,...,e1,a2,...,e5 correspond to bits 0,...,24.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef __BMI2__
#include <immintrin.h>
#endif

using Mask = std::uint32_t;
constexpr int side = 5;
constexpr int squares = side * side;
constexpr Mask limit = Mask{1} << squares;
constexpr Mask all = limit - 1;
constexpr Mask left_column = 1 | (1 << 5) | (1 << 10) | (1 << 15) | (1 << 20);
constexpr Mask right_column = left_column << 4;
Mask neighbours(Mask points) {
    return all & (((points & ~left_column) >> 1) | ((points & ~right_column) << 1) |
                  (points >> side) | (points << side));
}
Mask low_bit(Mask points) { return points & -points; }
int count(Mask points) { return __builtin_popcount(points); }
bool single(Mask points) { return points && !(points & (points - 1)); }

// An isolated vacancy is a candidate. For a vacancy adjacent to another
// vacancy, either colour survives placement itself. To immobilise both colours,
// two distinct neighbouring stones (one per colour) must be in atari with
// this sole liberty. Both stones therefore have only this vacant neighbour.
Mask possible_frozen(Mask occupied, Mask& single_neighbour_stones) {
    const Mask empty = all ^ occupied;
    Mask once = 0, twice = 0;
    for (Mask stones = occupied; stones; stones &= stones - 1) {
        const Mask empty_neighbours = neighbours(low_bit(stones)) & empty;
        if (single(empty_neighbours)) {
            single_neighbour_stones |= low_bit(stones);
            twice |= once & empty_neighbours;
            once |= empty_neighbours;
        }
    }
    return (empty & ~neighbours(empty)) | twice;
}

Mask component(Mask stones, Mask seed) {
    Mask previous;
    do {
        previous = seed;
        seed |= neighbours(seed) & stones;
    } while (previous != seed);
    return seed;
}

// For each colour, collect all unique liberties of its atari groups and all
// liberties of its groups with at least two liberties. Return -1 if invalid.
int active_count(Mask black, Mask white) {
    const Mask empty = all ^ (black | white);
    const Mask immediate = neighbours(empty) & empty;
    std::array<Mask, 2> colours{black, white}, atari{}, multiple{};
    for (int c = 0; c < 2; ++c) {
        for (Mask rest = colours[c]; rest;) {
            const Mask group = component(colours[c], low_bit(rest));
            rest &= ~group;
            const Mask liberties = neighbours(group) & empty;
            if (!liberties) return -1;
            if (single(liberties)) atari[c] |= liberties;
            else multiple[c] |= liberties;
        }
    }
    const Mask black_moves = (immediate | multiple[0]) & ~atari[1];
    const Mask white_moves = (immediate | multiple[1]) & ~atari[0];
    return count(black_moves | white_moves);
}

// Independent check at each reported position: try every placement and verify
// that every resulting component retains a liberty.
bool valid_board(Mask black, Mask white) {
    const Mask empty = all ^ (black | white);
    for (Mask stones : {black, white}) {
        for (Mask rest = stones; rest;) {
            const Mask group = component(stones, low_bit(rest));
            if (!(neighbours(group) & empty)) return false;
            rest &= ~group;
        }
    }
    return true;
}
int trial_count(Mask black, Mask white) {
    int moves = 0;
    for (Mask rest = all ^ (black | white); rest; rest &= rest - 1) {
        const Mask point = low_bit(rest);
        moves += valid_board(black | point, white) || valid_board(black, white | point);
    }
    return moves;
}
Mask next_fixed_size(Mask points) {
    const Mask lowest = low_bit(points), next = points + lowest;
    return next | (((next ^ points) >> 2) / lowest);
}
Mask symmetry(Mask points, int rotations, bool reflected) {
    Mask result = 0;
    for (; points; points &= points - 1) {
        const int i = __builtin_ctz(points);
        int x = i % side, y = i / side;
        if (reflected) x = side - 1 - x;
        for (int r = 0; r < rotations; ++r) {
            const int old_x = x;
            x = side - 1 - y;
            y = old_x;
        }
        result |= Mask{1} << (x + side * y);
    }
    return result;
}
// Cache each symmetry on each of the five rows, then OR the row images.
struct Symmetries {
    Mask rows[8][side][1 << side]{};
    Symmetries() {
        for (int s = 0; s < 8; ++s)
            for (int y = 0; y < side; ++y)
                for (int bits = 0; bits < (1 << side); ++bits)
                    rows[s][y][bits] = symmetry(Mask(bits) << (side * y), s / 2, s % 2);
    }
    Mask image(Mask points, int s) const {
        Mask result = 0;
        for (int y = 0; y < side; ++y) {
            result |= rows[s][y][points & ((1 << side) - 1)];
            points >>= side;
        }
        return result;
    }
};
int main(int argc, char** argv) {
    const int first_rank = argc > 1 ? std::stoi(argv[1]) : 0;
    const int last_rank = argc > 2 ? std::stoi(argv[2]) : 17;
    if (first_rank < 0 || last_rank > 17 || first_rank > last_rank)
        throw std::invalid_argument("expected ranks 0 <= first <= last <= 17");
    const Symmetries sym;
    std::cout << "rank occupied_masks candidate_masks represented_colourings qualifying_boards D4_orbits\n";
    for (int rank = first_rank; rank <= last_rank; ++rank) {
#ifdef __BMI2__
        std::vector<Mask> balanced_codes;
        for (Mask code = 0; code < (Mask{1} << rank); ++code)
            if (count(code) == (rank + 1) / 2) balanced_codes.push_back(code);
#endif
        std::uint64_t masks = 0, candidates = 0, checked = 0, qualified = 0, orbits = 0;
        std::array<std::uint64_t, 9> histogram{};
        Mask example_b = 0, example_w = 0;
        for (Mask occupied = (Mask{1} << rank) - 1; occupied < limit;
             occupied = occupied ? next_fixed_size(occupied) : limit) {
            ++masks;
            Mask weak_stones = 0;
            if (count(possible_frozen(occupied, weak_stones)) < squares - rank - 8) continue;
            const Mask empty = all ^ occupied;
            const Mask near_empty = neighbours(empty) & empty;
            const Mask strong_stones = occupied ^ weak_stones;
            ++candidates;
            // Positions are counted on a labelled board. Evaluate one
            // mask per geometric orbit and weight its colourings by orbit size.
            std::array<int, 8> stabiliser{};
            int n_stabilising = 0;
            bool representative = true;
            for (int s = 0; s < 8; ++s) {
                const Mask other = sym.image(occupied, s);
                if (other < occupied) { representative = false; break; }
                if (other == occupied) stabiliser[n_stabilising++] = s;
            }
            if (!representative) continue;
            const int weight = 8 / n_stabilising;
            // A valid board with alternating stone counts is reachable: every
            // subposition of a valid board is valid (Remark 2.11).
#ifdef __BMI2__
            for (Mask code : balanced_codes) {
                const Mask black = _pdep_u32(code, occupied);
#else
            for (Mask sub = occupied + 1; sub; ) {
                const Mask black = (sub - 1) & occupied;
                sub = black;
                if (count(black) != (rank + 1) / 2) continue;
#endif
                    const Mask white = occupied ^ black;
                    checked += weight;
                    // A neighbouring strong stone already guarantees at least
                    // two liberties for its group. Captures are possible only
                    // next to weak stones of the opposite colour.
                    const Mask black_certain = (near_empty | neighbours(strong_stones & black))
                                                & ~neighbours(weak_stones & white);
                    const Mask white_certain = (near_empty | neighbours(strong_stones & white))
                                                & ~neighbours(weak_stones & black);
                    if (count(empty & (black_certain | white_certain)) > 8) continue;
                    const int active = active_count(black, white);
                    if (active >= 0 && active <= 8) {
                        if (rank <= 13 && trial_count(black, white) != active)
                            throw std::runtime_error("move check disagrees");
                        if (!qualified) { example_b = black; example_w = white; }
                        qualified += weight;
                        histogram[active] += weight;
                        bool colour_representative = true;
                        for (int i = 0; i < n_stabilising; ++i)
                            if (sym.image(black, stabiliser[i]) < black) colour_representative = false;
                        orbits += colour_representative;
                    }
            }
        }
        std::cout << rank << ' ' << masks << ' ' << candidates << ' ' << checked << ' '
                  << qualified << ' ' << orbits << std::endl;
        if (qualified) {
            for (int i = 0; i <= 8; ++i)
                if (histogram[i]) std::cout << "active=" << i << " boards=" << histogram[i] << '\n';
            for (int y = side - 1; y >= 0; --y) {
                std::cout << y + 1 << ' ';
                for (int x = 0; x < side; ++x) {
                    const Mask p = Mask{1} << (x + side * y);
                    std::cout << (p & example_b ? 'B' : p & example_w ? 'W' : '.');
                }
                std::cout << '\n';
            }
            std::cout << "  abcde\n";
            if (argc == 1) break;
        }
    }
    return 0;
}
