"""ID 491. Finite tests of a continued-fraction construction, no float arithmetic."""
from fractions import Fraction as Q
from itertools import product,combinations

def cf(w):
    a,b,p,q=1,0,0,1
    for d in w:
        a,b,p,q=p,q,d*p+a,d*q+b
    assert abs(p*b-a*q)==1
    return a,b,p,q

def cylinder(w):
    a,b,p,q=cf(w)
    lo,hi=sorted((Q(p,q),Q(p+a,q+b)))
    assert hi-lo==Q(1,q*(q+b))
    assert 2*9**len(w)*(hi-lo)>=1
    assert max(abs(q*z-p) for z in [lo,hi])<Q(1,q)
    return lo,hi

def compare(A,B):
    assert A[1]<=B[0] or B[1]<=A[0]
    return 1 if A[1]<=B[0] else -1

def check(w):
    r=w[::-1]
    assert cf(w)[3]==cf(r)[3]
    assert cylinder(w) and cylinder(r)
    digits=list(product((1,2),repeat=2))
    cells=[(cylinder(w+d),cylinder(r+d[::-1])) for d in digits]
    signs={compare(X,Y)*compare(V,W) for (X,V),(Y,W) in combinations(cells,2)}
    assert signs=={-1,1}

level=[(1,2)]
for j in range(3):
    N=2*3**j
    assert len(set(level))==len(level)==2**(N//2-1)
    for w in level:
        check(w)
    D=[cf(w)[3] for w in level]
    print("491 length, pairs, min and max q",N,len(level),min(D),max(D))
    if j<2:
        level=[w+v+w for w in level for v in product((1,2),repeat=N)]

# A long deterministic branch tests more than the first two extension steps.
w=(1,2)
for j in range(7):
    check(w)
    if j<6:
        w=w+tuple(1+((i*i+j*i+3*j)%7)%2 for i in range(len(w)))+w
print("491 long branch length, denominator bits", len(w),cf(w)[3].bit_length())
