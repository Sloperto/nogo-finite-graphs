"""Check the first blocked half-turn by breadth-first enumeration on six odd grids."""


def first_blocker(width, height):
    center = (0, 0)
    board = {
        (x, y)
        for x in range(-(width // 2), width // 2 + 1)
        for y in range(-(height // 2), height // 2 + 1)
    }
    neighbors = {
        (x, y): {(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)} & board
        for x, y in board
    }

    def opposite(point):
        x, y = point
        return -x, -y

    def valid(black, white):
        empty = board - black - white
        for stones in (black, white):
            unseen = set(stones)
            while unseen:
                stack = [unseen.pop()]
                has_liberty = False
                while stack:
                    adjacent = neighbors[stack.pop()]
                    if adjacent & empty:
                        has_liberty = True
                    same_group = adjacent & unseen
                    unseen.difference_update(same_group)
                    stack.extend(same_group)
                if not has_liberty:
                    return False
        return True

    # At the start of a White turn, the white stones determine the board.
    states = {frozenset()}
    turn = 0
    while states:
        turn += 1
        following = set()
        for white in states:
            black = {center} | {opposite(point) for point in white}
            for point in board - black - white:
                after_white = white | {point}
                if not valid(black, after_white):
                    continue
                if not valid(black | {opposite(point)}, after_white):
                    return 2 * turn
                following.add(after_white)
        states = following
    return None


if __name__ == "__main__":
    for width, height in ((3, 3), (3, 5), (3, 7), (5, 5), (5, 7), (7, 7)):
        ply = first_blocker(width, height)
        print(f"{width} x {height}   {ply}")
        assert ply == (6 if width == 3 else 8)
