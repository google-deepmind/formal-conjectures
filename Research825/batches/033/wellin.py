"""ID 213. Exact composite witnesses, mixed-modulus residues and CRT."""
from math import gcd, isqrt, prod


def primes_to(n):
    ok = bytearray(b'\x01')*(n+1)
    ok[:2] = b'\x00\x00'
    for k in range(2, isqrt(n)+1):
        if ok[k]:
            ok[k*k::k] = bytes((n-k*k)//k+1)
    return [p for p in range(n+1) if ok[p]]


primes = primes_to(999999)
assert len(primes) == 78498
prefix = 0
for n,p in enumerate(primes[:128]):
    prefix = prefix*10**len(str(p))+p
    if n in (0,1,3):
        assert prefix in primes
    elif n == 2:
        assert prefix == 235
    elif n < 127:
        assert pow(2, prefix-1, prefix) != 1
    else:
        assert len(str(prefix)) == 355
        assert pow(2, prefix-1, prefix) == 1
print("213 certified prime indices below 127", [0,1,3], "Fermat survivor at 127")

# Prefixes start at index zero. A known small divisor is proper for n >= 4.
mod = 420
factors = primes[:25]
small = prod(factors)
b = 0
composite = []
by_residue = {}
units_of_small = 0
current = best = 0
for n,p in enumerate(primes):
    b = (b*10**len(str(p))+p) % (mod*small)
    if n < 4:
        continue
    z = b % mod
    assert gcd(z,20)==1
    g = gcd(b, small)
    if g > 1:
        current += 1
        best = max(best,current)
        if current >= 4:
            start = composite[-3]
            by_residue[start] = by_residue.get(start,0)+1
    else:
        current = 0
        units_of_small += 1
    composite.append(z)
assert set(by_residue) == {x for x in range(mod) if gcd(x,20)==1}
print("213 modulo 420, classes starting four composites, minimum count",
      len(by_residue),min(by_residue.values()))
print("213 sieving through 97, survivors, longest certified composite block",
      units_of_small,best)

# Lift a linear pattern mod 420 to force exact valuations at four fresh primes.
u,v = 20,21
slope,start = 100,17
qs = (11,13,17,19)
exponents = (1,2,3,4)
V = v*prod(q**(e+1) for q,e in zip(qs,exponents))
r,s = start,slope
for i,(q,e) in enumerate(zip(qs,exponents)):
    m = q**(e+1)
    h = V//m
    r += h*((q**e-i-r)*pow(h,-1,m)%m)
    s += h*((1-s)*pow(h,-1,m)%m)
assert gcd(s,V)==1
for i,(q,e) in enumerate(zip(qs,exponents)):
    assert (r+i*s) % (q**(e+1)) == q**e
    assert (r+i*s-start-i*slope) % v == 0
assert gcd(start,u)==1 and slope%u==0
print("213 CRT odd part, initial residue, increment", V,r%V,s%V)
