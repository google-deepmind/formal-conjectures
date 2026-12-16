"""ID 103. Integer Laurent-polynomial checks, no floating point."""
from itertools import product
from math import comb, gcd

def mul(z,w):
    a,b=z
    c,d=w
    return (a*c-b*d,a*d+b*c)

def power(z,j):
    y=(1,0)
    for _ in range(j):
        y=mul(y,z)
    return y

def coeffs(p,a,b,r):
    # (z*T + conjugate(z)*T^{-1})^r in Z[i][T]/(T^p-1)
    z=(a,b)
    w=(a,-b)
    C=[(0,0)]*p
    for j in range(r+1):
        l=(2*j-r)%p
        u,v=mul(power(z,j),power(w,r-j))
        x,y=C[l]
        C[l]=x+comb(r,j)*u,y+comb(r,j)*v
    return C

def test(p):
    s=(p-1)//2
    assert {i%p for i in range(-s,s+1)}==set(range(p))
    assert all(gcd(r,p)==1 for r in range(2,s+1))
    # Sum T^(j*d) vanishes modulo 1+...+T^(p-1) for d nonzero.
    for d in range(1,p):
        assert sorted((j*d)%p for j in range(p))==list(range(p))
    tested=0
    for a,b,r in product(range(-4,5),range(-4,5),range(2,s+1)):
        C=coeffs(p,a,b,r)
        assert C[r]==power((a,b),r)
        assert all(C[k]==(0,0) for k in range(r+1,s+1))
        assert all(C[-j]==(u,-v) for j,(u,v) in enumerate(C))
        tested+=1
    print('103 prime, one-map threshold, Laurent tests',p,p-1,tested)
    if p<=11:
        samples=[(0,0),(1,2),(-2,1),(-1,0),(0,1)]
        rows=[[coeffs(p,a,b,r) for a,b in samples] for r in range(2,s+1)]
        passed=0
        for seq in product(range(len(samples)),repeat=s-1):
            # Clear 2^s for the sum of powers.
            vanishes=all(sum((1<<(s-r))*rows[r-2][seq[r-2]][j][part] for r in range(2,s+1))==0
                         for j in range(2,s+1) for part in (0,1))
            assert vanishes==(not any(seq))
            passed+=1
        print('103 prime, triangular assignments tested',p,passed)

for p in (5,7,11,13,17,19,23,29,31):
    test(p)
