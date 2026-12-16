"""ID 295. Exact bounded checks on the two transfer steps, Python 3.9+."""
from collections import Counter
from itertools import product
from math import gcd, isqrt

# D = -discriminant. Values from Sage CM tables, not recomputed from periods.
js = {3:0, 4:1728, 7:-3375, 8:8000, 11:-32768, 12:54000, 16:287496,
      19:-884736, 27:-12288000, 28:16581375, 43:-884736000,
      67:-147197952000, 163:-262537412640768000}
limit = 40000
classes = Counter()
for a in range(1, isqrt(limit//3)+1):
    for b in range(1-a, a+1):
        for c in range(a + (b < 0), (limit + b*b)//(4*a) + 1):
            if gcd(a, b, c) == 1:
                classes[4*a*c-b*b] += 1
assert set(classes) == {D for D in range(3, limit+1) if D%4 in (0,3)}
assert {D for D,h in classes.items() if h == 1} == set(js)
print("295: primitive reduced forms", sum(classes.values()), "discriminants", len(classes))
for j in js.values():
    # Short curve y^2=x^3+Ax+B. For general j use scaled integral coefficients.
    A, B = -3*j*(j-1728), -2*j*(j-1728)**2
    if j == 0:
        A, B = 0, 1
    if j == 1728:
        A, B = 1, 0
    u, v = -48*A, -864*B
    delta = -16*(4*A**3+27*B**2)
    assert delta and u**3 - v**2 == 1728*delta and u**3 == j*delta
print("295: 13 CM table entries checked on integral models")
for p in (2,3,5,7):
    points = list(product(range(p), repeat=2))
    n = 0
    for a,b,c,d in product(range(p),repeat=4):
        values = {((a*x+b*y)%p, (c*x+d*y)%p) for x,y in points}
        invertible = (a*d-b*c)%p != 0
        assert (len(values)==p*p) == invertible
        n += invertible
    assert n == (p*p-1)*(p*p-p)
    print("295: p",p,"additive automorphisms",n)
