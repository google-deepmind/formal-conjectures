"""ID 031. Exhaust all normalized vertices by integer elimination, no LP solver."""
from itertools import combinations, accumulate
from math import gcd


def vertices(n):
    # Coordinates are d positive gaps plus a final homogeneous coordinate.
    d = n - 1
    rows = [tuple(int(i == j) for j in range(d)) + (-1,) for i in range(d)]
    for i, j, k in combinations(range(n), 3):
        for a, b in ((2, -1), (1, -2)):
            rows.append((0,)*i + (a,)*(j-i) + (b,)*(k-j) + (0,)*(n-k))
    # A basis needs a unit-gap equation, listed before all homogeneous equations.
    def walk(start, basis):
        # basis holds expressions for old variables in current free coordinates
        # up to a common positive scale. The homogeneous coordinate remains last.
        left = len(basis[0]) - 1
        limit = d if start == 0 else len(rows) - left + 1
        for index in range(start, limit):
            row = rows[index]
            coeff = [sum(w*x for w,x in zip(row,col)) for col in zip(*basis)]
            pivot = next((j for j in range(left) if coeff[j]), None)
            if pivot is None:
                continue
            if coeff[pivot] < 0:
                coeff = [-x for x in coeff]
            p = coeff[pivot]
            new = []
            for v in basis:
                a = v[pivot]
                z = tuple(p*x - a*t for j,(x,t) in enumerate(zip(v,coeff)) if j != pivot)
                if max(z) <= 0:
                    break
                new.append(z)
            else:
                if left > 1:
                    yield from walk(index+1,new)
                else:
                    gaps = tuple(z[0] for z in new[:-1])
                    if min(gaps) >= new[-1][0]:
                        g = gcd(*gaps)
                        yield tuple(accumulate((x // g for x in gaps), initial=0))
    eye = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    yield from walk(0,eye)


def score(A):
    return sum(x != y and 3*y - 2*x in A for x in A for y in A)


def run(n):
    if n < 2:
        return 0, tuple(range(n)), 1
    candidates = set(vertices(n))
    assert all(A[-1] <= 3**(n-2) for A in candidates)
    best = min(candidates, key=lambda A: (-score(A), A))
    return score(best), best, len(candidates)


if __name__ == "__main__":
    for n in range(7):
        print('Green 24', n, *run(n), flush=True)
