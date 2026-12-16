"""ID 212. Exact singleton spatial census and a compressed eastern oracle."""
from collections import Counter
from fractions import Fraction


def classes(n):
    # Bit zero of the eastern word is position +1.
    labels = [0]
    for k in range(1, n+1):
        pool, nxt = {}, []
        for x in range(1 << k):
            pair = []
            for b in (0, 1):
                y = ((2*x+b) ^ (x | (x >> 1))) % (1 << (k-1))
                pair.append((b | (x & 1), labels[y]))
            key = tuple(pair)
            nxt.append(pool.setdefault(key, len(pool)))
        labels = nxt
    return labels


def census(n, rows, centers, N):
    labels = classes(n)
    mask = (1 << n)-1
    sides, pairs, outputs = Counter(), Counter(), {}
    black = 0
    for t, row in enumerate(rows[:N]):
        # Bits of row have index i+10 for physical position i.
        west = ((row << n) >> 10) & mask
        east = (row >> 11) & mask
        s = (centers[t], labels[east])
        y = sum(centers[t+j+1] << j for j in range(n))
        assert outputs.setdefault((s, y), west) == west
        pairs[s, west] += 1
        sides[s] += 1
        black += y.bit_count()
    R = Fraction(2**n, N)*sum(Fraction(k*k, sides[s]) for (s, _), k in pairs.items())
    # D = n - H(W|S) <= log2 R. Thus bias^2 <= 2 ln R / n <= 2(R-1)/n.
    bias = Fraction(2*black-n*N, n*N)
    discrepancy = 2*sum(centers[:N])-N
    assert abs(Fraction(discrepancy, N)-bias) <= Fraction(n+1, N)
    assert n*bias*bias <= 2*(R-1)
    # Round up R to an integer number of millionths.
    return len(set(labels)), -(-R.numerator*10**6 // R.denominator)


if __name__ == '__main__':
    N = 65536
    row, rows, centers = 1, [], []
    for t in range(N+10):
        if t < N:
            # Keep only positions -10 through 10, aligned around bit 10.
            rows.append(((row << 10) >> t) & ((1 << 21)-1))
        centers.append((row >> t) & 1)
        row = (row << 2) ^ ((row << 1) | row)
    assert centers[:8] == [1, 1, 0, 1, 1, 1, 0, 0]
    assert sum(centers[:N]) == 32877
    print('212 prefix N, black, discrepancy', N, sum(centers[:N]), 2*sum(centers[:N])-N)
    for n in (2, 4, 6, 8, 10):
        print('212 width, classes, ceil(R millionths)', n, *census(n, rows, centers, N))
