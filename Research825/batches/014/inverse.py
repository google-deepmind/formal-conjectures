"""Finite local checks for 074. Python 3, no floating point or random choices."""
from itertools import combinations
from math import isqrt


def primes(n):
    return [p for p in range(2,n+1) if all(p % j for j in range(2,isqrt(p)+1))]


def local():
    # Exhaust the fibre bound for the vertex and for selected surplus values.
    tested = 0
    for p in primes(13)[1:]:
        for a,b in [(1,0),(2,-3),(-1,4)]:
            f = [(a*x*x+b)%p for x in range(p)]
            vals = sorted(set(f))
            assert len(vals)==(p+1)//2
            for k in range(len(vals)+1):
                best = p
                for bad in combinations(vals,k):
                    lost = sum(y in bad for y in f)
                    assert lost >= max(0,2*k-1)
                    best = min(lost,best)
                    tested += 1
                assert best==max(0,2*k-1)
    print("074 quadratic omission tests",tested)


def example():
    tested = inert = 0
    extra = {2*i*i for i in range(1,101)}
    for p in primes(12000):
        if p <= 10000:
            continue
        residues = {x*x%p for x in range((p+1)//2)}
        out = {x%p for x in extra}
        assert len(out)==100
        assert (2 in residues)==(p%8 in (1,7))
        if p%8 in (3,5):
            inert += 1
            allowed = range((p+999)//1000,(p+1)//2)
            assert 2*99*p <= 397*len(allowed)
            excluded = {0} | {j*j%p for j in allowed[:99]}
            assert len(excluded)==100 and not (out & residues)
            residues -= excluded
        assert len(residues | out)==(p+1)//2
        tested += 1
    print("074 primes in (10000,12000], inert, forced outliers",tested,inert,len(extra))


def diagonal():
    # Small analogue, 3 exceptions, cutoff p/10. Each stage preserves its predecessor.
    P = primes(3000)
    old = set()
    frozen = {}
    for N in [30,100,300]:
        cand = {n for n in range(1,N+1)
                if all(n%p not in forbidden for p,forbidden in frozen.items())}
        for p in P:
            if p<=50 or p in frozen or p>10*N or p%8 not in (3,5):
                continue
            # Remove the two least-popular opposite pairs in the allowed range.
            hits = {}
            for n in cand:
                r = min(n%p,(-n)%p)
                hits[r] = hits.get(r,0)+1
            choices = range((p+9)//10,(p+1)//2)
            t,u = sorted(choices,key=lambda x:(hits.get(x,0),x))[:2]
            banned = {0,t,u,p-t,p-u}
            frozen[p] = banned
            cand = {n for n in cand if n%p not in banned}
        assert old <= cand
        old = cand
        values = {n*n for n in cand} | {2,8,18}
        assert all(len({v%p for v in values})<=(p+1)//2 for p in P if p>50)
        print("074 toy stage N, frozen primes, bases",N,len(frozen),len(cand))


if __name__=="__main__":
    local()
    example()
    diagonal()
