"""Exact Hall rejection ratios over F_2. Vectors are positive bit masks."""
from itertools import combinations
from math import comb, prod
from fractions import Fraction as F

def coordinate(d,r,q):
    return comb(d,r)*prod(F(q**r-q**i,q**d-q**i) for i in range(r))

def rejection(n,t,q):
    g = {}
    for k in range(t,n+1):
        g[k]=1-sum(comb(k-t,j-t)*coordinate(k-1,j-1,q)*g[j]
                   for j in range(t,k))
    return sum(comb(n-t,k-t)*coordinate(n,k-1,q)*g[k] for k in g)

def independent(b):
    span={0}
    for x in b:
        if x in span: return False
        span |= {x^y for y in span}
    return True

def dot(x,y):
    return (x&y).bit_count()%2

def accepts(N,b):
    if not N: return True
    return any(dot(N[0],x) and accepts(N[1:],b[:i]+b[i+1:]) for i,x in enumerate(b))

rows=[(1,2,4,8),(4,8,10,1),(7,13,9,15)]
assert all(map(independent,rows)) and all(map(independent,zip(*rows)))
normals=[8,5,11,6]
assert all(not dot(x,y) for row in rows for x,y in zip(row,normals))
assert all(map(independent,combinations(normals,3))) and not independent(normals)
for n in range(2,5):
    bases=[b for b in combinations(range(1,2**n),n) if independent(b)]
    for t in range(2,n+1):
        N=[2**i for i in range(n-1)]+[2**(t-1)-1]
        failed=sum(not accepts(N,b) for b in bases)
        assert rejection(n,t,2)==F(failed,len(bases))
        if n==t==4:
            assert sum(not accepts(normals,b) for b in bases)==failed
        print('573 n,t,failed,total',n,t,failed,len(bases))

# Distinct check in odd characteristic. Enumerate lines rather than vectors.
from itertools import product, permutations
for q in (3,5,7):
    points=[x for x in product(range(q),repeat=3) if next((a for a in x if a),0)==1]
    assert len(points)==q*q+q+1
    counts=[0,0]
    total=0
    for b in combinations(points,3):
        (a,c,d),(e,f,g),(h,i,j)=b
        if (a*(f*j-g*i)-c*(e*j-g*h)+d*(e*i-f*h))%q==0:
            continue
        total+=1
        for t in (2,3):
            if not any(x[0] and y[1] and sum(z[:t-1])%q for x,y,z in permutations(b)):
                counts[t-2]+=1
    assert total==(q*q+q+1)*(q*q+q)*q*q//6
    for t in (2,3):
        assert F(counts[t-2],total)==rejection(3,t,q)
    print('573 odd field, failed by support 2 and 3, total',q,counts,total)
