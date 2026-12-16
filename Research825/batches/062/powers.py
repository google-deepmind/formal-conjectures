"""ID 363. Rational interval separation, independent of transcendence inputs."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt

H = 128
S = 2**96
J = 36

def small_log(a, b):
    # 1 <= a/b <= 2. Positive terms, followed by a geometric tail majorant.
    assert b <= a <= 2*b
    z = F(a-b, a+b)
    y = z*z
    t = 2*z
    s = F(0)
    for i in range(J):
        s += t/(2*i+1)
        t *= y
    u = s + t/((2*J+1)*(1-y))
    return int(S*s), -((-S*u)//1)

two = small_log(2, 1)

@lru_cache(None)
def log(n):
    k = n.bit_length()-1
    a, b = small_log(n, 2**k)
    return a+k*two[0], b+k*two[1]

def main():
    intervals = []
    counts = {}
    for p in range(2,48):
        if any(p%d == 0 for d in range(2,isqrt(p)+1)):
            continue
        lo, hi = log(p)
        counts[p] = 0
        for a in range(2,H+1):
            for b in range(1,a):
                if a >= p*b or gcd(a,b)>1:
                    continue
                L = (log(a)[0]-log(b)[1])*S//hi
                U = -((log(b)[0]-log(a)[1])*S//lo)
                assert 0 < L <= U < S
                intervals.append((L,U,p,a,b))
                counts[p] += 1
    intervals.sort()
    minimum = min((v[0]-u[1],u[2:],v[2:]) for u,v in zip(intervals,intervals[1:]))
    assert minimum[0] > 0
    print(counts)
    print("intervals",len(intervals),"smallest certified gap in units 2^-96", minimum)
    print("width at most",max(U-L for L,U,*_ in intervals))
    # Composite-base controls. Distinct bases are insufficient for integrality.
    assert 4 == 2**2 and 9 == 3**2

if __name__ == "__main__":
    main()
