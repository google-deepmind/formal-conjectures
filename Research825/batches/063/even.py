"""ID 367. Signed ternary counts, class numbers and a rational triangle family."""
from math import isqrt, gcd
from fractions import Fraction as F

X = 100000
M = X//2
sf = bytearray([1])*(M+1)
spf = list(range(M+1))
for p in range(2,isqrt(M)+1):
    if spf[p] != p:
        continue
    for i in range(p*p,M+1,p):
        spf[i] = min(spf[i],p)
    for i in range(p*p,M+1,p*p):
        sf[i] = 0

def single_prime(v):
    found = False
    while v > 1:
        p = spf[v]
        e = 0
        while v%p==0:
            v //= p
            e += 1
        if e%2:
            if found or p%8 != 5 or e%4 != 1:
                return False
            found = True
    return found

def triples(w):
    r = [0]*(M+1)
    for z in range(isqrt(M//w)+1):
        for x in range(isqrt((M-w*z*z)//4)+1):
            b = w*z*z+4*x*x
            weight = 2*(2 if x else 1)*(2 if z else 1)
            for y in range(1,isqrt(M-b)+1,2):
                r[b+y*y] += weight
    return r

C,D = triples(32),triples(8)
# Reduced forms [a,2b,c] of discriminant -8m with m odd and squarefree.
h = [0]*(M+1)
for a in range(1,isqrt(8*M//3)+1):
    for b in range(a//2+1):
        for c in range(a,(2*M+b*b)//a+1):
            twice = a*c-b*b
            if twice%4 == 2:
                h[twice//2] += 1 if b==0 or 2*b==a or a==c else 2
for residue in (1,3,5,7):
    sample = [m for m in range(residue,M+1,8) if sf[m]]
    hits = [m for m in sample if 2*C[m]==D[m]]
    print('m mod 8, total, equal',residue,len(sample),len(hits))
    if residue in (3,7):
        assert all(C[m]==D[m]==0 for m in sample)
    else:
        assert all(D[m]==2*h[m] for m in sample)
    if residue == 5:
        passed = []
        for m in sample:
            R = sum(single_prime(m-8*z*z) for z in range(1,isqrt(m//8)+1,2))
            assert (2*C[m]-D[m]-2*h[m]+16*R)%32==0
            if (h[m]-8*R)%16 == 0:
                passed.append(m)
            if spf[m]==m:
                assert (2*C[m]-D[m])%8 == 4
        print('pass mod 16, mod 32',sum(h[m]%8==0 for m in sample),len(passed))
        miss = next(m for m in passed if 2*C[m]!=D[m])
        print('false positive n,C,D,h',2*miss,C[miss],D[miss],h[miss])

family = []
for t in range(7,10000,8):
    m = t*(4*t*t-1)
    if m > M:
        break
    if sf[m]:
        a,b,c = 4*t,4*t*t-1,4*t*t+1
        assert a*a+b*b==c*c and a*b==4*m and 2*C[m]==D[m]
        family.append(2*m)
print('family',family)
# Rational scaling gives nonintegral triangle certificates as well.
witnesses = {}
for u in range(2,401):
    for v in range(1,u):
        if (u-v)%2==0 or gcd(u,v)>1:
            continue
        area = u*v*(u*u-v*v)
        if area%2:
            continue
        for d in range(1,51):
            m,rem = divmod(area,2*d*d)
            if rem or m>M or m%8!=5 or not sf[m] or m in witnesses:
                continue
            a,b,c = F(2*u*v,d), F(u*u-v*v,d), F(u*u+v*v,d)
            assert a*a+b*b==c*c and a*b==4*m and 2*C[m]==D[m]
            witnesses[m]=(a,b,c)
print('certified distinct 10 mod 16',len(witnesses),'first',2*min(witnesses),witnesses[min(witnesses)])
