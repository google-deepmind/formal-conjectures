"""ID 358. Ordinary ideal classes by regular continued fractions, Python 3."""
from fractions import Fraction as F
from math import isqrt, prod

X = 30000
omega = [0]*(X+1)
squarefree = [True]*(X+1)
for p in range(2, X+1):
    if omega[p] == 0:
        for i in range(p, X+1, p):
            omega[i] += 1
        for i in range(p*p, X+1, p*p):
            squarefree[i] = False
cycles = {}
for d in range(2, X+1):
    D = d if d % 4 == 1 else 4*d
    if squarefree[d] and D <= X:
        assert D not in cycles
        cycles[D] = {}

# Reduced (sqrt(D)+b)/(2a), c=(D-b*b)/(4a). No floating point.
for a in range(1, isqrt(X)+1):
    for c in range(1, min(isqrt(X), X//(4*a))+1):
        for b in range(abs(a-c)+1, isqrt(X-4*a*c)+1):
            D = b*b+4*a*c
            if D in cycles:
                q = (isqrt(D)+b)//(2*a)
                B = 2*a*q-b
                A, rem = divmod(D-B*B, 4*a)
                assert rem == 0 and A > 0
                cycles[D][a,b] = A,B
h = {}
for D, f in cycles.items():
    assert f and set(f) == set(f.values())
    h[D] = 0
    while f:
        start = x = next(iter(f))
        while x in f:
            x = f.pop(x)
        assert x == start
        h[D] += 1
    assert h[D] % (2**max(0, omega[D]-2)) == 0
assert (h[5], h[40], h[229]) == (1, 2, 3)
for limit in [1000, 10000, X]:
    v = [k for D,k in h.items() if D <= limit]
    print(limit, len(v), v.count(1), sum(k%3 != 0 for k in v),
          sum(k%3 == 0 and k%9 != 0 for k in v), sum(k%9 == 0 for k in v))
upper = prod(1-F(1,3**k) for k in range(2,33))
lower = upper*(1-F(1,2*3**32))
print('trillionths enclosing C', int(lower*10**12), int(upper*10**12)+1)
print('millionths enclosing required excess', int((lower-F(5,6))*10**6),
      int((upper-F(5,6))*10**6)+1)
for t in (4,13):
    law = {0:F(5,6)+F(1,36*t), 1:F(1,6)-F(1,36*(t-1)), t:F(1,36*t*(t-1))}
    assert min(law.values()) > 0 and sum(law.values()) == 1
    assert sum(w*(2*y+1) for y,w in law.items()) == F(4,3)
    assert sum(w*(2*y+1)**2 for y,w in law.items()) == F(22,9)
    assert (law[0] > upper if t == 4 else law[0] < lower)
    print('model', t, law)
