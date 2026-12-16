"""ID 366. Exact ternary counts, independent residue tests, rational witnesses."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod

N = 16384

def signed(u):
    return 2 if u else 1

def counts(k):
    out = [0]*(N+1)
    for z in range(isqrt(N//k)+1):
        for x in range(isqrt((N-k*z*z)//2)+1):
            t = k*z*z+2*x*x
            for y in range(1,isqrt(N-t)+1,2):
                out[t+y*y] += 2*signed(x)*signed(z)
    return out

def residues():
    same, other = [0]*(N+1), [0]*(N+1)
    for u in range(isqrt(N)+1):
        if u%4 == 2:
            continue
        for v in range(u%2,isqrt(N-u*u)+1,4 if u%2==0 else 2):
            t = u*u+v*v
            for y in range(1,isqrt(N-t)+1,2):
                n = y*y+t
                eq = (y*y%16 == u*u%16 == v*v%16) if u%2 else t%32==0
                (same if eq else other)[n] += 2*signed(u)*signed(v)
    return same,other

def decompose(m):
    s = 1
    for d in range(2,isqrt(m)+1):
        while m%(d*d)==0:
            s *= d
            m //= d*d
    return m,s

def main():
    A,B = counts(32),counts(8)
    a,b = residues()
    sf = {n for n in range(1,N+1,2) if decompose(n)[1]==1}
    cases, hits = Counter(), Counter()
    for n in range(1,N+1,2):
        c = n%8
        delta = 2*A[n]-B[n]
        if c==1:
            assert B[n]>0 and delta == a[n]-b[n]
        elif c==3:
            assert B[n]>0 and 6*delta == 3*a[n]-b[n]
        else:
            assert A[n]==B[n]==0
        if n in sf:
            cases[c] += 1
            hits[c] += (delta==0)
    print("squarefree, matches by class", sorted(cases.items()), sorted(hits.items()))
    print("first nonempty matches", [(n,A[n],B[n]) for n in sorted(sf)
                                      if 2*A[n]==B[n]>0][:8])
    witnesses = set()
    for r in range(1,2002,2):
        vals = [decompose(m) for m in (r,4*r-1,4*r+1)]
        n = prod(v for v,_ in vals)
        s = prod(t for _,t in vals)
        assert n*s*s==r*(16*r*r-1) and (n+r)%8==0
        l,h,c = (Fraction(z,2*s) for z in (16*r*r-1,8*r,16*r*r+1))
        assert l*l+h*h==c*c and l*h==2*n
        if n<=N:
            assert n in sf and 2*A[n]==B[n]
        witnesses.add(n)
    print("distinct witnesses",len(witnesses),"in range",len(witnesses & sf),
          "by class",sorted(Counter(n%8 for n in witnesses).items()))

    # Independent primitive Euclid parameter search, bounded by the larger parameter.
    table = [None]+[decompose(i) for i in range(1,4097)]
    seen = set()
    for m in range(2,2049):
        for v in range(1+m%2,m,2):
            if gcd(m,v)!=1:
                continue
            n = table[m][0]*table[v][0]*table[m-v][0]*table[m+v][0]
            if n>N or n%2==0 or n in seen:
                continue
            s = isqrt(m*v*(m*m-v*v)//n)
            l,h,c = (Fraction(z,s) for z in (m*m-v*v,2*m*v,m*m+v*v))
            assert l*l+h*h==c*c and l*h==2*n and n in sf and 2*A[n]==B[n]
            seen.add(n)
    missing = sorted(n for n in sf-seen if 2*A[n]==B[n])
    print("direct area hits",len(seen),"nonempty",sum(B[n]>0 for n in seen),
          "first misses",missing[:8])

    assert missing[0]==23
    n,p,q,r = 23,42025,17,8506680
    assert r*r == p*(p*p-n*n*q**4)
    l,h,c = Fraction(p*p-n*n*q**4,r*q),Fraction(2*n*p*q,r),Fraction(p*p+n*n*q**4,r*q)
    assert l*l+h*h==c*c and l*h==2*n
    print("elliptic rescue",n,l,h,c)

if __name__=="__main__":
    main()
