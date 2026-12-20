"""ID 432: direct checks, logarithmic bound and perturbed origins."""
from math import isqrt, gcd
from fractions import Fraction

def prime(m):
    return m >= 2 and all(m%d for d in range(2,isqrt(m)+1))

primes = [p for p in range(2,1427) if prime(p)]
P = 1
values = []
for i,p in enumerate(primes):
    P *= p
    # e > 65/24 by four Taylor terms beyond the constant.
    assert (P+1)*24**p < 65**p
    if i < 11:
        m = 2
        while not prime(P+m):
            m += 1
        q = primes[i+1]
        assert q <= m < q*q and gcd(P,m) == 1 and prime(m)
        R = P+1
        while not prime(R):
            R -= 1
        assert m <= (P+m-R)+1
        values.append(m)
print("432: exact initial offsets",values,"small log bounds",len(primes))
assert values == [3,5,7,13,23,17,19,23,37,61,67]
delta = Fraction(23,10**9)
assert (1+delta)**2 + Fraction(1,10**19) < 1+Fraction(47,10**9)

for Q in [2,6,30]:
    for k in range(1,100000):
        m = 2
        while not prime(k*Q+m):
            m += 1
        if not prime(m):
            print("432: first perturbed failure, Q,k,m,Qk+m", Q,k,m,Q*k+m)
            assert gcd(m,Q*k) == 1
            break
    else:
        raise AssertionError(Q)
