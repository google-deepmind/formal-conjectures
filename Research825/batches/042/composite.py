"""ID 263. Four-digit prime-power test and local reconstruction. Python 3."""
from math import gcd, isqrt


def left(n, mod):
    s, f = 0, 1
    for i in range(1, n+1):
        s = (s + f) % mod
        f = i*f % mod
        if not f:
            break
    return s


def four_digits(p):
    # Coefficients to degree 2 of each rising product, modulo p^4.
    m = p**4
    L = D = E = 0
    f, d, e = 1, 0, 0
    for j in range(p):
        if j:
            f, d, e = j*f % m, (j*d + f) % m, (j*e + d) % m
        L, D, E = L+f, D+d, E+e
    assert (f+1) % p == 0
    W = (f+1)//p
    A = 1-p + (W+2)*p**2 - (4*W+6)*p**3
    B = -p**2 + (W+4)*p**3
    pred = (A*L + B*D - p**3*E) % m
    direct = left(m, m)
    assert pred == direct
    assert direct % p**2 == ((1-p)*L) % p**2
    assert L % p != 0
    return L % m, D % p, E % p, W % p, direct, (A*L) % m


def main():
    rows = {p: four_digits(p) for p in range(3, 4096, 2)
            if all(p % q for q in range(3, isqrt(p)+1, 2))}
    print("odd primes tested", len(rows))
    for j in (1, 2, 3):
        print(("D", "E", "W")[j-1], "zeros", [p for p, r in rows.items() if not r[j]])
    for p in (3, 5, 557, 607):
        print(p, "L D E W full and scalar-only residues", rows[p])
    print("scalar-only cube failures", sum(r[4] % p**3 != r[5] % p**3 for p, r in rows.items()))
    print("scalar-only fourth-power successes", [p for p, r in rows.items() if r[4] == r[5]])

    # All local divisibilities at once via the gcd, independent of prime testing.
    N = 8192
    shifts = (0, 34, 64, 314)
    local = {c: [1]*(N+1) for c in shifts}
    for p in range(2, N+1):
        if any(p % q == 0 for q in range(2, isqrt(p)+1)):
            continue
        r = p
        while r <= N:
            v = left(r, r)
            for c in shifts:
                if (v-c) % r == 0:
                    for n in range(r, N+1, r):
                        local[c][n] *= p
            r *= p
    for n in range(1, N+1):
        v = left(n, n)
        for c in shifts:
            assert local[c][n] == gcd(n, v-c)
        assert n <= 2 or local[0][n] != n
    print("gcd checks", N*len(shifts))
    for c in shifts:
        print(c, sum(local[c][n] == n for n in range(3, N+1)), [r for r in (5,25,125,625) if local[c][r] == r])


if __name__ == "__main__":
    main()
