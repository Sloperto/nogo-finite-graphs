"""Check the four-point witness in boundary-monotonicity.md (Python 3)."""
from functools import lru_cache
from itertools import product

POINTS = frozenset("abcd")
BLACK, WHITE = "B", "W"
OPPONENT = {BLACK: WHITE, WHITE: BLACK}
BLOCKERS = {
    BLACK: tuple(map(frozenset, ("a", "b", "c"))),
    WHITE: tuple(map(frozenset, ("ac", "bc", "d"))),
}
SAFE = {BLACK: frozenset("c"), WHITE: frozenset("d")}
EMPTY = (frozenset(), frozenset())


def make_graph(edges):
    adjacency = {v: set() for v in POINTS}
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    return adjacency


def supported(stones, vacant, safe, graph):
    unseen = set(stones)
    while unseen:
        pending = [unseen.pop()]
        group = set(pending)
        neighbours = set()
        while pending:
            v = pending.pop()
            neighbours.update(graph[v])
            new = unseen.intersection(graph[v])
            pending.extend(new)
            group.update(new)
            unseen.difference_update(new)
        if group.isdisjoint(safe) and neighbours.isdisjoint(vacant):
            return False
    return True


class Game:
    def __init__(self, black_edges):
        self.graph = {
            BLACK: make_graph(black_edges),
            WHITE: make_graph(("ab", "cd", "ac", "bc")),
        }

    def valid(self, placement):
        black, white = placement
        vacant = POINTS - black - white
        return (
            all(not blocker <= white for blocker in BLOCKERS[BLACK])
            and all(not blocker <= black for blocker in BLOCKERS[WHITE])
            and supported(black, vacant, SAFE[BLACK], self.graph[BLACK])
            and supported(white, vacant, SAFE[WHITE], self.graph[WHITE])
        )

    def legal(self, placement, turn):
        black, white = placement
        for v in sorted(POINTS - black - white):
            child = (black | {v}, white) if turn == BLACK else (black, white | {v})
            if self.valid(child):
                yield v, child

    @lru_cache(None)
    def wins(self, placement, turn):
        return any(not self.wins(child, OPPONENT[turn]) for _, child in self.legal(placement, turn))

    def winning_moves(self, placement, turn):
        return [v for v, child in self.legal(placement, turn)
                if not self.wins(child, OPPONENT[turn])]


def main():
    old = Game(("ab", "cd"))
    new = Game(("ab", "cd", "bc"))
    common = 0
    for colours in product(".BW", repeat=4):
        cells = dict(zip("abcd", colours))
        placement = tuple(frozenset(v for v in POINTS if cells[v] == colour)
                          for colour in (BLACK, WHITE))
        if not old.valid(placement) or not new.valid(placement):
            continue
        common += 1
        old_black = set(old.legal(placement, BLACK))
        new_black = set(new.legal(placement, BLACK))
        old_white = set(old.legal(placement, WHITE))
        new_white = set(new.legal(placement, WHITE))
        assert old_black <= new_black and new_white <= old_white, placement
        for turn in (BLACK, WHITE):
            black_wins_old = old.wins(placement, turn) == (turn == BLACK)
            black_wins_new = new.wins(placement, turn) == (turn == BLACK)
            assert not black_wins_old or black_wins_new, (placement, turn)

    assert old.winning_moves(EMPTY, BLACK) == []
    assert new.winning_moves(EMPTY, BLACK) == ["a", "b"]
    print(f"{common} common valid placements; both turns checked ({common * 2} states).")
    print("From the empty placement with Black to move: D loses; D' wins by a or b.")


if __name__ == "__main__":
    main()
