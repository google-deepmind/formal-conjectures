"""ID 424. Two congruence checks and a direct Fermat residue orbit per prime."""
from math import isqrt
from collections import Counter

N = 2_000_000
prime = bytearray([1]) * (N + 1)
for p in range(2, isqrt(N) + 1):
    if prime[p]:
        prime[p*p::p] = bytes((N-p*p)//p + 1)
W, S, D = [], [], Counter()
tested = 0
for p in range(3, N+1, 2):
    if not prime[p]:
        continue
    tested += 1
    t = (p-1) & (1-p)
    q = p*p
    a = pow(2, t, q)
    wieferich = pow(2, p-1, q) == 1
    if wieferich:
        W.append((p, t, a % p))
    x = 2
    for n in range(t.bit_length()-1):
        if x % p == p-1:
            D[n] += 1
            if x == q-1:
                S.append((p, n))
            assert (x == q-1) == wieferich
            break
        x = x*x % q
    else:
        assert a % p != 1
    assert (a == 1) == (a % p == 1 and wieferich) == (bool(S) and S[-1][0] == p)
print("424 odd primes tested", tested, "W (p,t,residue mod p)", W)
print("424 number of prime divisors by index", sorted(D.items()), "square hits", S)
assert tested == 148932 and not S
