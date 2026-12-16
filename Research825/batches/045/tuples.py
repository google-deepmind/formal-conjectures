"""ID 277. Fixed-class squarefree sieve and an independent normalization check."""
from math import gcd,isqrt,prod
from itertools import combinations
from collections import Counter
from fractions import Fraction

def flags(bound):
    prime = bytearray([1])*(bound+1)
    prime[:2] = bytes(2)
    sf = bytearray([1])*(bound+1)
    sf[0]=0
    for p in range(2,isqrt(bound)+1):
        if prime[p]:
            prime[p*p::p] = bytes(bound//p-p+1)
            sf[p*p::p*p] = bytes(bound//(p*p))
    return prime,sf

def factors(x):
    assert x>0
    d=2
    while d*d<=x:
        if x%d==0:
            yield d
            while x%d==0:
                x//=d
        d+=1
    if x>1:
        yield x

def normalize(forms):
    L = sorted(set(forms))
    if any(gcd(a,b)>1 for a,b in L):
        return None
    primes = {p for p in range(2,len(L)+1) if list(factors(p))==[p]}
    for a,b in L:
        primes.update(factors(a))
    for (a,b),(c,d) in combinations(L,2):
        primes.update(factors(abs(a*d-b*c)))
    W,r=1,0
    for p in sorted(primes):
        local = next((t for t in range(p) if all((a*t+b)%p for a,b in L)), None)
        if local is None:
            return None
        r += W*((local-r)*pow(W,-1,p)%p)
        W *= p
    return L,W,r

def run(X=250000):
    assert normalize([(1,0),(1,1)]) is None
    assert normalize([(1,0),(1,2),(1,4)]) is None
    assert normalize([(7,14),(1,3)]) is None
    forms = [(1,0),(2,1),(3,2),(1,0)]
    L,W,r = normalize(forms)
    assert (W,r)==(6,5)
    A = [a*W for a,b in L]
    B = [a*r+b for a,b in L]
    prime,sf = flags(max(a*X+b for a,b in zip(A,B)))
    hist = Counter()
    seed = hit = None
    for t in range(X):
        n = W*t+r
        y = tuple(a*t+b for a,b in zip(A,B))
        assert y == tuple(a*n+b for a,b in L)
        if not prime[y[0]]:
            continue
        assert all(gcd(u,v)==1 for u,v in combinations(y,2))
        if not all(sf[u] for u in y):
            hist['squareful']+=1
            continue
        m=sum(prime[u] for u in y)
        hist[m]+=1
        if m==1 and seed is None and t>1:
            seed=(t,y)
        if m==3 and seed and hit is None:
            hit=(t,y)
    assert seed and hit
    d=hit[0]-seed[0]
    assert all(prime[a*d+b] for a,b in zip(A,seed[1]))
    assert all(gcd(a,b)==1 and b>a for a in A for b in seed[1])
    print("277 X, histogram",X,sorted(hist.items(),key=str))
    print("277 seed and later full hit", seed,hit)
    ratio=Fraction(1)
    for p in (5,7,11,13,17,19,23,29,31):
        units = [t for t in range(p*p) if (A[0]*t+B[0])%p]
        keep = sum(all((a*t+b)%(p*p) for a,b in zip(A[1:],B[1:])) for t in units)
        assert keep==p*(p-1)-2
        ratio *= Fraction(keep,len(units))
    print("277 finite local product through 31",ratio)

if __name__=="__main__":
    run()
