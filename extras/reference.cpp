// A second exact solver. Flood-fill every stone group after every placement.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>

class Board {
    // Keep a border of sentinel cells to simplify four-neighbour iteration.
    std::array<int, 49> cells{};
    std::array<int, 25> points{};
    std::array<std::uint64_t, 49> weight{};
    std::uint64_t key = 0;
    std::unordered_map<std::uint64_t, bool> memo;

    bool valid() const {
        std::array<bool, 49> seen{};
        for (int point : points) {
            const int colour = cells[point];
            if (!colour || seen[point]) continue;
            bool liberty = false;
            std::array<int, 25> queue{};
            queue[0] = point;
            seen[point] = true;
            int tail = 1;
            for (int head = 0; head < tail; ++head) {
                for (int delta : {-7, -1, 1, 7}) {
                    int next = queue[head] + delta;
                    if (!cells[next]) liberty = true;
                    if (cells[next] == colour && !seen[next]) {
                        seen[next] = true;
                        queue[tail++] = next;
                    }
                }
            }
            if (!liberty) return false;
        }
        return true;
    }

    bool move(int point, int colour) {
        if (cells[point]) return false;
        cells[point] = colour;
        if (!valid()) {
            cells[point] = 0;
            return false;
        }
        key += colour * weight[point];
        return true;
    }

    void undo(int point) {
        key -= cells[point] * weight[point];
        cells[point] = 0;
    }

    bool wins(int colour) {
        auto cached = memo.find(key);
        if (cached != memo.end()) return cached->second;
        // Distinct move ordering from the bitboard solver.
        for (auto it = points.rbegin(); it != points.rend(); ++it) {
            int point = *it;
            if (!move(point, colour)) continue;
            bool win = !wins(3 - colour);
            undo(point);
            if (win) {
                memo.emplace(key, true);
                return true;
            }
        }
        memo.emplace(key, false);
        return false;
    }

public:
    Board() {
        cells.fill(-1);
        std::uint64_t power = 1;
        for (int i = 0; i < 25; ++i) {
            int point = 8 + i % 5 + 7 * (i / 5);
            points[i] = point;
            cells[point] = 0;
            weight[point] = power;
            power *= 3;
        }
    }

    void play(const std::string& name, int colour) {
        if (name.size() != 2 || name[0] < 'a' || name[0] > 'e' ||
            name[1] < '1' || name[1] > '5') throw std::invalid_argument("coordinate");
        int point = points[name[0] - 'a' + 5 * (name[1] - '1')];
        if (!move(point, colour)) throw std::invalid_argument("illegal prefix");
    }

    void label(int colour) {
        for (int i = 0; i < 25; ++i) {
            int point = points[i];
            const char* result = "illegal";
            if (move(point, colour)) {
                result = wins(3 - colour) ? "loss" : "win";
                undo(point);
            }
            std::cout << static_cast<char>('a' + i % 5) << 1 + i / 5 << ' ' << result << '\n';
        }
    }
};

int main(int argc, char** argv) {
    Board board;
    int colour = 1;
    for (int i = 1; i < argc; ++i) {
        board.play(argv[i], colour);
        colour = 3 - colour;
    }
    board.label(colour);
}
