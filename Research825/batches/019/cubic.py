"""ID 098: exact line counts, cubic interpolation and the two transfer branches."""
from itertools import combinations, product
from math import gcd, comb

def line(a,b):
    x,y=a
    u,v=b
    i,j,k=y-v,u-x,x*v-u*y
    d=gcd(i,j,k)
    if i<0 or (i==0 and j<0):
        d=-d
    return i//d,j//d,k//d

def rich(P):
    lines={}
    for a,b in combinations(P,2):
        lines.setdefault(line(a,b),set()).update((a,b))
    return [frozenset(s) for s in lines.values() if len(s)>=3]

def on_cubic(S):
    # Fraction-free elimination on the ten monomial columns.
    A=[[x**i*y**(d-i) for d in range(4) for i in range(d+1)] for x,y in S]
    assert len(A)==10
    last=1
    for j in range(9):
        pivot=next((k for k in range(j,10) if A[k][j]),None)
        if pivot is None:
            return True
        A[j],A[pivot]=A[pivot],A[j]
        for k in range(j+1,10):
            for l in range(j+1,10):
                u=A[j][j]*A[k][l]-A[k][j]*A[j][l]
                assert u%last==0
                A[k][l]=u//last
        last=A[j][j]
    return A[9][9]==0

def check(P):
    n=len(P)
    lines=rich(P)
    m=len(lines)
    pairs=sum(len(L)*(len(L)-1) for L in lines)
    assert pairs>=6*m
    assert all(2*sum(a in L for L in lines)<=n-1 for a in P)
    print("098 points, triple lines, ordered pairs, maximum line",n,m,pairs,max(map(len,lines)))
    if max(map(len,lines))==3:
        assert all(sum(x for x,y in L)==0 for L in lines)
        assert on_cubic(P[:10])
    else:
        assert 2*m>7*n
        S=set(sorted(max(lines,key=len))[:4])
        for _ in range(2):
            L=next(L for L in lines if S.isdisjoint(L))
            S.update(sorted(L)[:3])
        assert on_cubic(S)
    for K in range(4,11):
        long=[L for L in lines if len(L)>K]
        removed=set().union(*long)
        kept=rich(set(P)-removed)
        assert 2*(m-len(kept))<=len(removed)*(n-1)
        assert max(map(len,kept),default=0)<=K
        assert sum(comb(len(L),5) for L in long)*120>=sum(len(L)*(K-3)**4 for L in long)
    return m

for r in (12,30,50):
    check([(x,x**3) for x in range(-r,r+1)])
for r in (9,12):
    check(list(product(range(r),repeat=2)))

P=list(product(range(5),range(3)))
P[-1]=(7,19)
Z=list(combinations(P,10))
good=[S for S in Z if on_cubic(S)]
lines=rich(P)
inc=sum(comb(len(L),5)*comb(len(P)-5,5) for L in lines)
assert inc==sum(sum(comb(len(set(S)&L),5) for L in lines) for S in good)
assert 0<inc<=252*len(good)
assert not on_cubic([(i,j) for i in range(4) for j in range(4-i)])
print("098 perturbed 5x3 grid: all ten-sets, cubic ten-sets, marked incidences",len(Z),len(good),inc)
