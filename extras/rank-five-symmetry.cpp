// Independent census of the boards fixed by nonidentity square symmetries.
// C++17. At each vacancy, try both colours and inspect all groups on the board.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Board = std::array<int, 25>;
using Orbit = std::vector<int>;
using Counts = std::array<std::uint64_t, 17>;

struct Grid {
    std::array<std::vector<int>, 25> adjacent;
    Grid() {
        for (int i = 0; i < 25; ++i) {
            if (i % 5 > 0) adjacent[i].push_back(i - 1);
            if (i % 5 < 4) adjacent[i].push_back(i + 1);
            if (i / 5 > 0) adjacent[i].push_back(i - 5);
            if (i / 5 < 4) adjacent[i].push_back(i + 5);
        }
    }

    bool valid(const Board &board) const {
        std::array<bool, 25> seen{};
        std::array<int, 25> queue;
        for (int i = 0; i < 25; ++i) {
            if (board[i] == 0 || seen[i]) continue;
            seen[i] = true;
            queue[0] = i;
            int tail = 1;
            bool has_liberty = false;
            for (int head = 0; head < tail; ++head) {
                for (int j : adjacent[queue[head]]) {
                    if (board[j] == 0) has_liberty = true;
                    if (board[j] != board[i] || seen[j]) continue;
                    seen[j] = true;
                    queue[tail++] = j;
                }
            }
            if (!has_liberty) return false;
        }
        return true;
    }

    bool qualifies(Board &board, const std::vector<Orbit> &cycles) const {
        if (!valid(board)) return false;
        int active = 0;
        for (const Orbit &cycle : cycles) {
            // The subject board is invariant under this symmetry. Legality
            // at one representative equals legality at every site in its orbit.
            int p = cycle.front();
            if (board[p]) continue;
            board[p] = 1;
            bool ok = valid(board);
            if (!ok) {
                board[p] = 2;
                ok = valid(board);
            }
            board[p] = 0;
            if (ok) active += cycle.size();
            if (active > 8) return false;
        }
        return true;
    }
};

enum Map { QUARTER, HALF, AXIS, DIAGONAL };
int transform(int point, Map map) {
    int x = point % 5, y = point / 5;
    if (map == QUARTER) return (4 - y) + 5 * x;
    if (map == HALF) return 24 - point;
    if (map == AXIS) return (4 - x) + 5 * y;
    return y + 5 * x;
}

std::vector<Orbit> get_cycles(Map map) {
    std::array<bool, 25> seen{};
    std::vector<Orbit> cycles;
    for (int p = 0; p < 25; ++p) {
        if (seen[p]) continue;
        Orbit cycle;
        for (int q = p; !seen[q]; q = transform(q, map)) {
            cycle.push_back(q);
            seen[q] = true;
        }
        cycles.push_back(cycle);
    }
    return cycles;
}

void enumerate(Board &board, const Grid &grid, const std::vector<Orbit> &cycles,
               std::size_t depth, int black, int white, Counts &counts) {
    if (black > 8 || white > 8) return;
    if (depth == cycles.size()) {
        if (black != white && black != white + 1) return;
        if (grid.qualifies(board, cycles)) ++counts[black + white];
        return;
    }
    const Orbit &cycle = cycles[depth];
    for (int colour = 0; colour <= 2; ++colour) {
        for (int p : cycle) board[p] = colour;
        int size = static_cast<int>(cycle.size());
        enumerate(board, grid, cycles, depth + 1, black + (colour == 1 ? size : 0),
                  white + (colour == 2 ? size : 0), counts);
    }
}

int main() {
    Grid grid;
    std::array<Counts, 4> counts{};
    for (Map map : {QUARTER, HALF, AXIS, DIAGONAL}) {
        Board board{};
        auto cycles = get_cycles(map);
        enumerate(board, grid, cycles, 0, 0, 0, counts[map]);
    }
    std::cout << "rank quarter half axis diagonal sum_nonidentity_fixed\n";
    for (int rank = 0; rank <= 16; ++rank) {
        const auto sum = 2 * counts[QUARTER][rank] + counts[HALF][rank]
                         + 2 * counts[AXIS][rank] + 2 * counts[DIAGONAL][rank];
        std::cout << rank;
        for (const auto &group : counts) std::cout << ' ' << group[rank];
        std::cout << ' ' << sum << '\n';
    }
    return 0;
}
