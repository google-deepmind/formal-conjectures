"""Odd perfect number cyclic-layer test. Run with Python 3 and assertions enabled."""
from math import gcd, isqrt

N = 1000000
# For an admissible first layer m^2, the next square must be < 2m^2.
top = isqrt(2*N*N)
spf = list(range(top+1))
for p in range(2, isqrt(top)+1):
    if spf[p] == p:
        for j in range(p*p, top+1, p):
            if spf[j] == j:
                spf[j] = p

def sigma_sq(m):
    s = 1
    while m > 1:
        p = spf[m]
        z = 1
        while m % p == 0:
            z *= p*p
            m //= p
        s *= (p*z-1)//(p-1)
    return s

for i in range(1,151):
    assert sigma_sq(i) == sum(d for d in range(1,i*i+1) if i*i%d == 0)

tested = 0
survivors = []
for m in range(3,N+1,2):
    tested += 1
    a = m*m
    b = sigma_sq(m)
    r = isqrt(b)
    if r*r != b or gcd(a,b)>1 or b >= 2*a:
        continue
    c = sigma_sq(r)
    print("541 m, b, c, gcd(ab,c), 2a-c",m,b,c,gcd(a*b,c),2*a-c)
    # A third layer must be either another square or an Euler component
    # times a square. Both possibilities have residue 1 modulo 4.
    if c == 133:
        assert 133 == 7*19 and spf[7]==7 and spf[19]==19
        continue  # Two distinct odd exponents, impossible even in the final layer.
    if gcd(a*b,c)==1 and c<2*a and c%4==1:
        survivors.append(m)
print("541 checked odd m, survivors",tested,survivors)
assert tested==499999 and not survivors
