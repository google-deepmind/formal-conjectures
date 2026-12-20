"""ID 425. Enumerate value triples, not exponent witnesses."""
from math import gcd, isqrt

LIMIT = 10**8
# 7 suffices for a unit base: any two positive reciprocals below a
# combined total of 1 sum to at most 5/6. A second unit forces C=2.
powers = {1: (1, 7)}
for a in range(2, isqrt(LIMIT)+1):
    v, m = a*a, 2
    while v <= LIMIT:
        if v not in powers or powers[v][1] < m:
            powers[v] = (a,m)
        v *= a
        m += 1
assert powers[64] == (2,6)
assert powers[81] == (3,4)
def strict(i,j,k):
    return i*j + j*k + k*i < i*j*k
assert not strict(6,3,2) and strict(7,3,2)
assert not strict(2,2,1000)
values = sorted(powers)
tall = [v for v in values if powers[v][1] >= 3]
found = set()
# At least one summand has an admissible exponent >= 3.
for x in tall:
    a, m = powers[x]
    for y in values:
        z = x + y
        if z > LIMIT:
            break
        if z not in powers or gcd(x,y) != 1:
            continue
        b, n = powers[y]
        c, k = powers[z]
        if not strict(m,n,k):
            continue
        assert gcd(a,b) == gcd(a,c) == gcd(b,c) == 1
        assert a**m + b**n == c**k == z
        assert 42*(m*n+n*k+k*m) <= 41*m*n*k
        assert (a*b*c)**42 < z**41
        found.update(((x,y,z),(y,x,z)))
print("425: cutoff, power values, tall values, ordered hits", LIMIT, len(values),len(tall),len(found))
print("425: up to exchange", sorted((x,y,z) for x,y,z in found if x <= y))
assert len(found) == 10
assert {(x,y,z) for x,y,z in found if x <= y} == {
    (1,8,9), (32,49,81), (128,4913,5041), (169,343,512), (243,14641,14884)
}
