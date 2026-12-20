"""ID 435. Pairs of fibers in a fixed cyclic period, with independent searches."""
from itertools import combinations, combinations_with_replacement
from math import gcd

def run(n,p,k):
    size=p**k
    assert n%size==0
    def sets(r):
        for s in combinations(range(1,n),r-1):
            yield (0,*s)
    def diffs(A):
        return sum(1<<j for j in {(a-b)%n for a in A for b in A if a!=b})
    def mobius(a):
        return 1 if a==1 else -sum(mobius(b) for b in range(1,a) if a%b==0)
    # Sum over all conjugates of the squared modulus of a Fourier coefficient.
    ram=[sum(d*mobius(n//d) for d in range(1,n+1) if n%d==0 and i%d==0) for i in range(n)]
    def zero(A,j):
        return sum(ram[(j*(a-b))%n] for a in A for b in A)==0
    def mask(items,bad):
        return sum(1<<i for i,t in enumerate(items) if not t&bad)
    v=0
    while n%p**(v+1)==0:
        v+=1
    T=[diffs(t) for t in sets(n//size)]
    L=[diffs(t) for t in sets(size)]
    Q=[diffs(t) for t in sets(size) if all(x%(n//p**v)==0 for x in t)]
    rows=[]
    for A in sets(size):
        bad=sum(1<<j for j in range(1,n) if not zero(A,j))
        J={j for j in range(1,v+1) if zero(A,n//p**j)}
        rows.append((mask(T,diffs(A)),mask(Q,bad),mask(L,bad),J))
    total=hits=extra=0
    for (t,u,w,J),(s,v1,z,K) in combinations_with_replacement(rows,2):
        ok=len(J&K)==k
        assert ok==bool(t&s)==bool(u&v1)
        assert not ok or w&z
        total+=1
        hits+=ok
        extra+=bool(w&z) and not ok
    print("435 N,p,k,normalised fibers,pairs,both,extra mixed spectra",n,p,k,len(rows),total,hits,extra)

for args in [(9,3,1),(12,2,2),(12,3,1),(16,2,2),(18,3,1)]:
    run(*args)
