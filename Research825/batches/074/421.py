"""Finite regressions for IDs 421–423, Python 3 standard library."""
from math import isqrt, prod

# Historical witnesses from Keller's table (see 421.md), complemented by
# Rajala/Woltman at 14, Bessell/Woltman at 22 and the F31 paper citation.
witnesses = {
    5: 641, 6: 274177, 7: 59649589127497217, 8: 1238926361552897,
    9: 2424833, 10: 45592577, 11: 319489, 12: 7*2**14+1, 13: 41365885*2**16+1,
    14: 1169_2808587307_4369829035_9938345963_7134038670_3423373313,
    15: 579*2**21+1, 16: 1575*2**19+1, 17: 59251857*2**19+1,
    18: 13*2**20+1, 19: 33629*2**21+1, 21: 534689*2**23+1,
    22: 64658705994591851009055774868504577, 23: 5*2**25+1,
    25: 48413*2**29+1, 26: 143165*2**29+1, 27: 141015*2**30+1,
    28: 25709319373*2**36+1, 29: 1120049*2**31+1, 30: 149041*2**32+1,
    31: 46931635677864055013377, 32: 1479*2**34+1,
    36: 5*2**39+1, 90: 198922467387*2**92+1, 667: 491628159*2**669+1,
}
assert set(range(5, 33)) - witnesses.keys() == {20, 24}
for n, d in witnesses.items():
    N = 2**n
    assert 1 < d and d.bit_length() <= N
    assert pow(2, N, d) == d - 1
    s = ((d-1) & -(d-1)).bit_length()-1
    assert 7*s <= 2*N
    if n <= 17:
        x = 2**s
        e = (2**N+1)//d
        u, v = sorted(((d-1)//x, (e-1)//x))
        assert u % 2 == v % 2 == 1 and (1+x*u)*(1+x*v) == 2**N+1
        t, rem = divmod(u+v, x)
        assert not rem and (t-u*u) % x == 0
        assert t+u*v == x * 2**(N-3*s)
print("421/423: exact proper divisor at", sorted(witnesses))

primes = [2**(2**j)+1 for j in range(5)]
for p in primes:
    assert all(p%d != 0 for d in range(2, isqrt(p)+1))
for n in range(1, 13):
    N = 2**n
    F = 2**N+1
    assert (pow(3, (F-1)//2, F) == F-1) == (n < 5)
    if n >= 5:
        for a in range(2, 13):
            assert (pow(a, F-1, F) == 1) == (pow(a, 2**(2*N//7), F) == 1)
print("421: Pepin 1..12, compressed congruence at 5..12 for bases 2..12")

phi = list(range(65536))
for p in range(2, len(phi)):
    if phi[p] == p:
        for j in range(p, len(phi), p):
            phi[j] -= phi[j]//p

for n in range(0, 13):
    N = 2**n
    P = min(n,5)  # justified by the exact checks through F11
    B = sum(2**j for j in range(P))
    C = (2*N-B)*2**P//2
    odd = [prod(primes[j] for j in range(P) if i>>j&1) for i in range(2**P)]
    assert C == sum(N-(m.bit_length()-1) for m in odd)
    assert 2**P*N < 2*C <= 2**(P+1)*N
    if n <= 4:
        found = {m for m in range(1, 2**N) if phi[m] & (phi[m]-1) == 0}
        assert found == {m<<a for m in odd for a in range(N) if m<<a < 2**N}
        assert len(found) == C
    if n >= 5:
        assert C == 32*N-496
    print("422/423: n, C, numerator and denominator of 2C/N", n, C, 2*C, N)

for n in range(12):
    N = 2**n
    P = min(n,5)
    C = (2*N-(2**P-1))*2**P//2
    P2 = min(n+1, 5)
    C2 = (4*N-(2**P2-1))*2**P2//2
    assert C2 == C + N*2**P + (n<5)*C
    assert (2*C <= C2 < 3*C) if n >= 5 else (3*C <= C2 < 4*C)

for stop in range(5, 13):
    # Model only. Declare all terms from 'stop' onward prime.
    q = stop-5
    K = 2**stop - 32
    C = 32*2**stop - 496
    for n in range(stop, stop+10):
        N = 2**n
        assert C*2**(q+1) == N*(N+1+K)
        C = 2*C+N*2**(n-q)
print("423: tested 12 actual steps and 8 hypothetical all-prime tails")
