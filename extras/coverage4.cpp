// A domain-only audit for the strong 4x4 NoGo certificate (v0.7, section 7.3).
// Build: c++ -O2 -std=c++20 coverage4.cpp -o coverage4
// Run:   ./coverage4 [strong4_full/certificate.txt]
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Mask = std::uint32_t;
using Key = std::uint32_t;
using Domain = std::unordered_set<Key>;
constexpr Mask full = (1u << 16) - 1;
using Transform = std::array<Mask, full + 1>;

Mask first(Mask set) { return set & (0u - set); }

struct Board {
    Mask black, white;
    int rank() const { return std::popcount(black | white); }
    Mask vacancies() const { return full ^ (black | white); }
    Board play(Mask point, bool move_black) const {
        return move_black ? Board{black | point, white} : Board{black, white | point};
    }
};

Key encode(Board b) { return (b.black << 16) | b.white; }
Board decode(Key k) { return {k >> 16, k & full}; }

Mask neighbours(Mask group) {
    return (((group & 0x7777u) << 1) | ((group & 0xeeeeu) >> 1)
            | (group << 4) | (group >> 4)) & full;
}

struct Rules {
    std::array<std::vector<Mask>, full + 1> boundaries;
    std::array<Transform, 8> images{};

    Rules() {
        for (Mask side = 1; side <= full; ++side) {
            Mask rest = side;
            while (rest) {
                Mask component = first(rest), next;
                while ((next = component | (neighbours(component) & side)) != component)
                    component = next;
                boundaries[side].push_back(neighbours(component) & ~component);
                rest &= ~component;
            }
        }
        for (int symmetry = 0; symmetry < 8; ++symmetry) {
            std::array<Mask, 16> point_image{};
            for (int i = 0; i < 16; ++i) {
                int x = i % 4, y = i / 4;
                if (symmetry >= 4) x = 3 - x;
                for (int turns = 0; turns < symmetry % 4; ++turns) {
                    int old_x = x; x = 3 - y; y = old_x;
                }
                point_image[i] = 1u << (4*y + x);
            }
            for (Mask set = 1; set <= full; ++set) {
                Mask p = first(set);
                images[symmetry][set] = images[symmetry][set ^ p] | point_image[std::countr_zero(p)];
            }
        }
    }

    bool valid(Board b) const {
        for (Mask side : {b.black, b.white})
            for (Mask boundary : boundaries[side])
                if ((boundary & b.vacancies()) == 0) return false;
        return true;
    }
    bool open(Board b) const {
        if (b.rank() >= 8) return false;
        int active = 0;
        for (Mask rest = b.vacancies(); rest; rest &= rest - 1) {
            Mask p = first(rest);
            if (valid(b.play(p, true)) || valid(b.play(p, false))) {
                if (++active == 9) return true;
            }
        }
        return false;
    }
    Key orbit(Board b) const {
        Key least = encode(b);
        for (const auto& img : images) {
            Key k = encode({img[b.black], img[b.white]});
            if (k < least) least = k;
        }
        return least;
    }
};

// In benchmark mode, enumerate placements directly, without playing histories.
Domain generate_domain(const Rules& rules) {
    Domain domain;
    for (Mask occupied = 0; occupied <= full; ++occupied) {
        int rank = std::popcount(occupied);
        if (rank > 7) continue;
        for (Mask black = occupied;; black = (black - 1) & occupied) {
            if (std::popcount(black) == (rank + 1) / 2) {
                Board b{black, occupied ^ black};
                if (encode(b) == rules.orbit(b) && rules.valid(b) && rules.open(b))
                    domain.insert(encode(b));
            }
            if (!black) break;
        }
    }
    return domain;
}

Board parse_board(const std::string& token) {
    Board b{0, 0};
    if (token.size() != 19) throw std::runtime_error("bad board length");
    for (int row = 0; row < 4; ++row) {
        if (row < 3 && token[5*row + 4] != '/') throw std::runtime_error("bad row separator");
        for (int x = 0; x < 4; ++x) {
            Mask p = 1u << (4*(3-row) + x);
            switch (token[5*row + x]) {
                case 'B': b.black |= p; break;
                case 'W': b.white |= p; break;
                case '.': break;
                default: throw std::runtime_error("bad board character");
            }
        }
    }
    return b;
}

// Only the rank and board prefix are relevant to the domain test.
Domain read_domain(const Rules& rules, const char* file) {
    std::ifstream input(file);
    if (!input) throw std::runtime_error("cannot open input");
    Domain domain;
    std::string line;
    while (std::getline(input, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream fields(line); int rank; std::string token;
        if (!(fields >> rank >> token)) throw std::runtime_error("bad entry prefix");
        Board b = parse_board(token);
        if (b.rank() != rank || std::popcount(b.black) != (rank + 1)/2
            || !rules.valid(b) || !rules.open(b)) throw std::runtime_error("ineligible row");
        if (!domain.insert(rules.orbit(b)).second) throw std::runtime_error("duplicate orbit");
    }
    if (input.bad()) throw std::runtime_error("input read error");
    return domain;
}

void audit(const Rules& rules, const Domain& domain) {
    if (!domain.contains(encode({0, 0}))) throw std::runtime_error("missing empty row");
    std::array<int, 8> rows{}, open_children{}, closed_children{};
    for (Key key : domain) {
        Board b = decode(key);
        int rank = b.rank();
        ++rows[rank];
        if (rank == 7) continue; // Every rank-8 child has at most eight vacancies.
        for (Mask rest = b.vacancies(); rest; rest &= rest - 1) {
            Board child = b.play(first(rest), rank % 2 == 0);
            if (!rules.valid(child)) continue;
            if (domain.contains(rules.orbit(child))) {
                ++open_children[rank]; // The row passed eligibility when the domain was built.
            } else {
                if (rules.open(child)) throw std::runtime_error("missing open successor orbit");
                ++closed_children[rank];
            }
        }
    }
    std::cout << "rank  rows  open_children  closed_children\n";
    for (int i = 0; i <= 7; ++i) {
        std::cout << i << "  " << rows[i];
        if (i < 7) std::cout << "  " << open_children[i] << "  " << closed_children[i];
        else std::cout << "  (child check unnecessary)";
        std::cout << '\n';
    }
}

int main(int argc, char** argv) {
    try {
        if (argc > 2) throw std::runtime_error("usage: coverage4 [strong-certificate.txt]");
        static const Rules rules;
        Domain domain = argc == 2 ? read_domain(rules, argv[1]) : generate_domain(rules);
        audit(rules, domain);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
