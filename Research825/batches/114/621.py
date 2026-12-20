"""Suffix ranks by minors versus a constructive triangular basis."""
from itertools import product,combinations
from fractions import Fraction as Q
from math import lcm

def det(M):
    if not M:return 1
    return sum((-1)**j*a*det([r[:j]+r[j+1:] for r in M[1:]]) for j,a in enumerate(M[0]))
def rank(M):
    for k in range(min(len(M),len(M[0])),0,-1):
        for rows in combinations(M,k):
            for cols in combinations(range(len(M[0])),k):
                if det([[r[i] for i in cols] for r in rows]):return k
    return 0
def basis(M):
    B={}
    for row in M:
        v=list(map(Q,row))
        for i in reversed(range(len(v))):
            if not v[i]:continue
            if i not in B:
                B[i]=[x/v[i] for x in v]
                break
            v=[x-v[i]*y for x,y in zip(v,B[i])]
    return B
def coords(M,B):
    for row in M:
        v=list(map(Q,row))
        c={}
        for i in sorted(B,reverse=True):
            c[i]=v[i]
            v=[x-c[i]*y for x,y in zip(v,B[i])]
        assert not any(v)
        yield c
passed=failed=zero=0
for v in product((-1,0,1),repeat=9):
    M=[v[i:i+3] for i in (0,3,6)]
    A,B=M[:1],M[1:]
    U,V=basis(A),basis(B)
    ok=True
    for j in range(3):
        N=[r[j:] for r in M]
        flag=rank(N)==rank(N[:1])+rank(N[1:])
        if not j:whole=flag
        ok &= flag
    assert ok==(not U.keys()&V.keys())
    if not ok:
        failed+=whole
        continue
    passed+=1
    list(coords(A,U))
    C=list(coords(B,V))
    D=lcm(*(x.denominator for c in C for x in c.values()))
    zero+=not U or not V
    for row,c in zip(B,C):
        assert all((D*x).denominator==1 for x in c.values())
        assert all(sum((D*c[i])*V[i][j]/D for i in V)==row[j] for j in range(3))
print(621,'accepted',passed,'including degenerate',zero,'full rank test alone overaccepts',failed)
