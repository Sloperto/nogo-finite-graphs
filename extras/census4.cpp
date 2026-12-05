// Build with c++ -O3 -std=c++20 census4.cpp -o census4
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Mask = unsigned;
constexpr Mask full = 65535;
std::array<Mask, 16> adjacent, power_of_three;
std::array<Mask, full + 1> neighbours, code;
std::array<std::array<Mask, full + 1>, 8> image;
std::array<std::vector<Mask>, full + 1> group_boundaries;
std::vector<unsigned char> value(43046721); // zero is unknown, one loss, two win
struct Counts {
    int positions{}, wins{}, covered{}, orbits{}, open_orbits{}, mirrors{}, mirror_wins{};
} counts;

Mask lowest(Mask points) { return points & -points; }

void prepare_board() {
    for (int i = 0; i < 16; ++i) {
        power_of_three[i] = i ? power_of_three[i-1] * 3 : 1;
        for (int j = 0; j < 16; ++j)
            if (std::abs(i/4 - j/4) + std::abs(i%4 - j%4) == 1) adjacent[i] |= 1u << j;
    }
    for (Mask s = 1; s <= full; ++s) {
        const Mask bit = lowest(s);
        const int i = std::countr_zero(bit);
        neighbours[s] = neighbours[s ^ bit] | adjacent[i];
        code[s] = code[s ^ bit] + power_of_three[i];
        for (int t = 0; t < 8; ++t) {
            int x = i % 4, y = i / 4;
            if (t & 4) x = 3 - x;
            for (int k = 0; k < (t & 3); ++k) {
                const int old_x = x;
                x = 3 - y;
                y = old_x;
            }
            image[t][s] = image[t][s ^ bit] | (1u << (x + 4*y));
        }
    }
    for (Mask s = 1; s <= full; ++s) {
        Mask remaining = s;
        while (remaining) {
            Mask group = lowest(remaining), old;
            do {
                old = group;
                group |= neighbours[group] & s;
            } while (old != group);
            group_boundaries[s].push_back(neighbours[group] & ~group);
            remaining &= ~group;
        }
    }
}

bool valid(Mask black, Mask white) {
    const Mask vacant = full ^ (black | white);
    for (Mask colour : {black, white})
        for (Mask boundary : group_boundaries[colour])
            if (!(boundary & vacant)) return false;
    return true;
}

bool winning(Mask black, Mask white, bool black_turn) {
    const Mask key = code[black] + 2 * code[white];
    if (value[key]) return value[key] == 2;
    unsigned active = 0;
    bool win = false;
    for (Mask remaining = full ^ (black | white); remaining; remaining &= remaining-1) {
        const Mask point = lowest(remaining);
        const bool legal_black = valid(black | point, white);
        const bool legal_white = valid(black, white | point);
        active += legal_black || legal_white;
        if (!(black_turn ? legal_black : legal_white)) continue;
        // Visit every legal child even when a winning move is already known.
        const bool child_loses = black_turn ? !winning(black | point, white, false)
                                            : !winning(black, white | point, true);
        win |= child_loses;
        if (!black_turn && image[2][black] == (white | point)) {
            ++counts.mirrors;
            counts.mirror_wins += child_loses;
        }
    }
    ++counts.positions;
    counts.wins += win;
    counts.covered += active <= 8;
    bool representative = true;
    for (const auto& transform : image) {
        if (code[transform[black]] + 2 * code[transform[white]] < key) {
            representative = false;
            break;
        }
    }
    counts.orbits += representative;
    counts.open_orbits += representative && active > 8;
    value[key] = win ? 2 : 1;
    return win;
}

int main() {
    prepare_board();
    const bool root = winning(0, 0, true);
    std::printf("Black wins empty board: %d\nPositions: %d\nMover wins: %d\n"
                "At most eight active: %d\nOrbits: %d\nOpen orbits: %d\n"
                "White mirror moves: %d\nWinning mirror moves: %d\n", root,
                counts.positions, counts.wins, counts.covered, counts.orbits,
                counts.open_orbits, counts.mirrors, counts.mirror_wins);
}
