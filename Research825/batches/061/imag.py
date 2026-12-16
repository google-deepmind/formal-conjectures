"""ID 357. Negative fundamental discriminants and exact reduced-form 3-torsion."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

def reduce_form(a, b, d):
    while True:
        b = a - (a-b) % (2*a)
        c, rem = divmod(b*b-d, 4*a)
        assert not rem
        if a <= c:
            return a, abs(b) if a == c else b, c
        a, b = c, -b

def killed_by_three(f):
    a, b, c = f
    d = b*b-4*a*c
    g = gcd(a,b)
    u = a//g
    v = pow(b//g, -1, u)
    return reduce_form(u*u, b - 2*u*c*v, d) == reduce_form(a, -b, d)

def sample(x):
    sf = bytearray([1])*(x+1)
    for k in range(2, isqrt(x)+1):
        sf[k*k::k*k] = bytes(x//(k*k))
    forms = {(m if m%4 == 3 else 4*m): [] for m in range(1, x+1)
             if sf[m] and (m%4 == 3 or 4*m <= x)}
    for a in range(1, isqrt(x//3)+1):
        for b in range(1-a, a+1):
            for c in range(a + (b<0), (x+b*b)//(4*a)+1):
                k = 4*a*c-b*b
                if k in forms:
                    forms[k].append((a,b,c))
    counts = Counter()
    for k, fs in forms.items():
        h = len(fs)
        assert h > 0
        v = 0
        while h%3 == 0:
            h //= 3
            v += 1
        t = 3**v if v < 2 else sum(map(killed_by_three, fs))
        assert t in [3**r for r in range(int(v>0), v+1)]
        if k == 4027:
            assert (v,t) == (2,9)
        counts[v,t] += 1
    n = len(forms)
    m = sum(c*((t-1)//2) for (v,t), c in counts.items())
    surplus = sum(c*((t-3)//2) for (v,t), c in counts.items() if v)
    assert counts[0,1] == n-m+surplus
    print(x, n, m, surplus, counts[0,1], counts[1,3], counts[2,3], counts[2,9],
          Fraction(surplus,m))
    print(sorted(counts.items()))

if __name__ == '__main__':
    for x in (10000, 50000, 100000):
        sample(x)
    # Rational enclosure for the limiting collision window.
    from math import prod
    upper = prod(1-Fraction(1,3**i) for i in range(1,17))
    lower = upper*(1-Fraction(1,2*3**16))
    assert Fraction(12025,100000) < 2*lower-1 < 2*upper-1 < Fraction(12026,100000)
    assert Fraction(16033,100000) < (2*lower-1)*4/3 < (2*upper-1)*4/3 < Fraction(16034,100000)
