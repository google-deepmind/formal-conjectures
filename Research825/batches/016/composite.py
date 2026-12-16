"""ID 082. Exact local tests of the one-quadratic obstruction."""
from math import isqrt,prod
from itertools import combinations
from collections import Counter

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def kernel(n):
    assert n
    D,y=n,1
    for t in range(2,isqrt(abs(n))+1):
        while D%(t*t)==0:
            D//=t*t
            y*=t
    assert D*y*y==n and all(D%(i*i) for i in range(2,isqrt(abs(D))+1))
    return D,y

def audit():
    tests=0
    best=0
    N=140
    ps=[3,5,7,11,13]
    for a in [-3,-2,-1,1,2,3]:
        for b in range(-4,5):
            for c in [0,7,40,120,165]:
                delta=b*b-4*a*c
                R={a*t*t+b*t+c:abs(2*a*t+b) for t in range(-25,26)}
                for A in combinations(sorted(x for x in R if 1<=x<=N),3):
                    B=[v for v in range(14,N+1) if delta!=4*a*v and all(prime(x+v) for x in A)]
                    if not B: continue
                    tests+=1
                    X=[R[x] for x in A]
                    assert all(r*r==4*a*x+delta for r,x in zip(X,A))
                    data=[kernel(delta-4*a*v) for v in B]
                    for p in ps:
                        xp={r%p for r in X}
                        counts=Counter(v%p for v in B)
                        forbidden={v for v in range(p) if any((r*r-(delta-4*a*v))%p==0 for r in xp)}
                        if a%p==0:
                            continue
                        assert not (forbidden & set(counts))
                        good={v for v in counts if any((r*r-(delta-4*a*v))%p==0 for r in range(p))}
                        assert len(good)<=p-len(xp)
                        assert sum(counts[v] for v in good)**2 <= (p-len(xp))*sum(n*n for n in counts.values())
                        for D in {d for d,_ in data}:
                            yp={y%p for d,y in data if d==D}
                            if any(t*t%p==D%p for t in range(1,p)):
                                assert len(xp)+len(yp)<=p
                    best=max(best,len(B))
    print("082 tested quadratic triples with nonempty partners, largest common partner count",tests,best)

def maximum(n):
    # For each possible side size, intersect common prime neighborhoods.
    rows=[sum(1<<(j-1) for j in range(1,n+1) if prime(i+j)) for i in range(1,n+1)]
    def walk(start,A,mask):
        nonlocal ans
        k=len(A)
        if k>len(ans[0]):
            ans=(A,[j+1 for j in range(n) if (mask>>j)&1][:k])
        for i in range(start,n):
            if k+n-i<=len(ans[0]):
                break
            nxt=mask & rows[i]
            if nxt.bit_count()>len(ans[0]):
                walk(i+1,A+[i+1],nxt)
    ans=([],[])
    walk(0,[],(1<<n)-1)
    A,B=ans
    assert len(A)==len(B) and all(prime(x+y) for x in A for y in B)
    print("082 N, largest balanced prime rectangle, passes size cutoff, witness",n,len(A),len(A)**100>=n**49,A,B)

if __name__=="__main__":
    audit()
    for n in [3,5,10,20,40,80,120]:
        maximum(n)
