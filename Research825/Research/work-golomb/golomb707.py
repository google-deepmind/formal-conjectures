"""Reproduce the two-ruler obstruction of github.com/shubhamphal/disjoint-golomb-rulers."""
from itertools import combinations


def normalized(prefix=(0,), used=0):
    """Enumerate 9-mark rulers in [0,46] whose smallest mark is 0."""
    count = 9 - len(prefix)
    if not count:
        yield prefix
        return
    # The remaining consecutive gaps are distinct positive integers.
    gap_budget = 46 - prefix[-1]
    total = 0
    candidate = 1
    for _ in range(count):
        while used & (1 << candidate):
            candidate += 1
        total += candidate
        if total > gap_budget:
            return
        candidate += 1
    for y in range(prefix[-1] + 1, 47 - count * (count - 1) // 2):
        fresh = 0
        for x in reversed(prefix):
            bit = 1 << (y - x)
            if used & bit:
                break
            fresh |= bit
        else:
            yield from normalized(prefix + (y,), used | fresh)


def check():
    rulers = [tuple(x + offset for x in r)
              for r in normalized() for offset in range(1, 48 - r[-1])]
    if not all(len({b - a for a, b in combinations(r, 2)}) == 36 for r in rulers):
        raise ValueError("Invalid generated ruler")
    print("Rulers in [1,47]", len(rulers))
    for label, condition, expected in [
        ("[1,45]", lambda r: r[-1] <= 45, False),
        ("[1,46]", lambda r: r[-1] <= 46, True),
        ("[1,47] without 2", lambda r: 2 not in r, False),
    ]:
        selected = [r for r in rulers if condition(r)]
        disjoint = [(a, b) for a, b in combinations(selected, 2) if set(a).isdisjoint(b)]
        if bool(disjoint) != expected:
            raise ValueError((label, len(disjoint)))
        print(label, len(selected), "rulers,", len(disjoint), "disjoint pairs")
        if disjoint:
            print("Example", disjoint[0])


if __name__ == "__main__":
    check()
