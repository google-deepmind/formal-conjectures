"""Enumerate every sorted positive integer triple for two published volumes."""
from math import isqrt


def check(n, expected):
    triples = []
    a = 1
    while a**3 <= n:
        if n % a == 0:
            rest = n // a
            for b in range(a, isqrt(rest) + 1):
                if rest % b == 0:
                    c = rest // b
                    triples.append((a*b + b*c + a*c, (a, b, c)))
        a += 1
    triples.sort()
    minimum = triples[0][0]
    minimizers = [d for surface, d in triples if surface == minimum]
    if (minimum, minimizers) != expected:
        raise ValueError((n, minimum, minimizers))
    print(f"volume {n}, triples {len(triples)}, minimum {minimum}, minimizers {minimizers}")


if __name__ == "__main__":
    check(3232819590, (6644911, [(1183, 1617, 1690), (1274, 1365, 1859)]))
    check(136541609120, (81424988, [(3838, 5656, 6290), (4040, 4921, 6868)]))
