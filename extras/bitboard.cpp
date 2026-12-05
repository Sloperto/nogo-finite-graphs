// Exact 5 x 5 NoGo search with a bitboard legality test.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
using Key = std::uint64_t;
constexpr int side = 5;
constexpr int size = side * side;
constexpr Mask full = (Mask(1) << size) - 1;
constexpr Mask leftColumn = (1u << 0) | (1u << 5) | (1u << 10) | (1u << 15) | (1u << 20);
constexpr Mask rightColumn = leftColumn << 4;

Mask neighbours(Mask points) {
    return (((points & ~leftColumn) >> 1) | ((points & ~rightColumn) << 1) |
            (points >> side) | (points << side)) & full;
}

Mask firstBit(Mask points) {
    return points & -points;
}

Mask group(Mask stones, Mask point) {
    Mask previous;
    do {
        previous = point;
        point |= neighbours(point) & stones;
    } while (point != previous);
    return point;
}

bool legal(Mask own, Mask opponent, Mask point) {
    if ((own | opponent) & point) return false;
    Mask empty = full ^ (own | opponent | point);
    Mask adjacent = neighbours(point);
    if (!(adjacent & empty) && !(neighbours(group(own | point, point)) & empty)) return false;
    Mask touching = adjacent & opponent;
    while (touching) {
        Mask enemyGroup = group(opponent, firstBit(touching));
        if (!(neighbours(enemyGroup) & empty)) return false;
        touching &= ~enemyGroup;
    }
    return true;
}

class Solver {
    // Store the full position with its value. A slot collision only discards a cached result.
    static constexpr int bits = 23;
    std::vector<Key> table = std::vector<Key>(1u << bits);
public:
    bool wins(Mask own, Mask opponent) {
        Key key = (Key(own) << size) | opponent;
        Key slot = (key * 0x9e3779b97f4a7c15ULL) >> (64 - bits);
        Key record = table[slot];
        if (record && (record >> 2) == key) return record & 1;
        Mask empty = full ^ (own | opponent);
        while (empty) {
            Mask point = firstBit(empty);
            empty ^= point;
            if (legal(own, opponent, point) && !wins(opponent, own | point)) {
                table[slot] = (key << 2) | 3;
                return true;
            }
        }
        table[slot] = (key << 2) | 2;
        return false;
    }
};

int main(int argc, char** argv) {
    Mask own = 0, opponent = 0;
    for (int i = 1; i < argc; ++i) {
        std::string move = argv[i];
        if (move.size() != 2 || move[0] < 'a' || move[0] > 'e' ||
            move[1] < '1' || move[1] > '5') throw std::invalid_argument("coordinate");
        Mask point = 1u << (move[0] - 'a' + side * (move[1] - '1'));
        if (!legal(own, opponent, point)) throw std::invalid_argument("illegal prefix");
        own |= point;
        std::swap(own, opponent);
    }
    Solver solver;
    for (int i = 0; i < size; ++i) {
        Mask point = 1u << i;
        const char* result = "illegal";
        if (legal(own, opponent, point)) {
            result = solver.wins(opponent, own | point) ? "loss" : "win";
        }
        std::cout << char('a' + i % side) << 1 + i / side << ' ' << result << '\n';
    }
}
