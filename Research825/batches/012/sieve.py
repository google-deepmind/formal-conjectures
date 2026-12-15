"""ID 065. Exact integer thresholds and branch-and-bound over all residue choices."""
from math import comb,isqrt,prod

def primes(N):
    return [p for p in range(2,2*isqrt(N)*2+8)
            if N**51<=p**100<2**100*N**51 and all(p%d for d in range(2,isqrt(p)+1))]

def audit(N):
    P=primes(N)
    assert (P[-1]+1)**100>=N**51 and (4*isqrt(N)+7)**100>=2**100*N**51
    masks=[[sum(1<<n for n in range(r,N,p)) for r in range(p)] for p in P]
    m=len(P)
    low=sum(N//p for p in P)-comb(m,2)
    assert P[0]**2>N
    nodes=0
    def search(A,free,tol):
        nonlocal nodes
        nodes+=1
        if not free:
            return []
        rows=[]
        for i in free:
            def penalty(X):
                return (X&~A).bit_count()-N//P[i]+m-len(free)
            costs=sorted((penalty(X),r) for r,X in enumerate(masks[i]))
            assert costs[0][0]>=0
            rows.append((costs[0][0],i,costs))
        base=sum(t[0] for t in rows)
        if base>tol: return None
        # The incremental penalty for every remaining option can only increase.
        _,i,costs=min(rows,key=lambda t:sum(v<=tol-base+t[0] for v,r in t[2]))
        for v,r in costs:
            if v>tol-base+costs[0][0]: break
            tail=search(A|masks[i][r],free-{i},tol-v)
            if tail is not None: return [(i,r)]+tail
        return None
    for gap in range(comb(m,2)+1):
        sol=search(0,set(range(m)),gap)
        if sol is not None:
            a=[(r+1)%P[i] for i,r in sorted(sol)]
            X={n for n in range(1,N+1) if any(n%p==r for p,r in zip(P,a))}
            assert len(X)==low+gap and len(a)==m
            if prod(P)<500000:
                from itertools import product
                from functools import reduce
                from operator import or_
                assert len(X)==min(reduce(or_,v).bit_count() for v in product(*masks))
            print('065 N, primes, Bonferroni, minimum, residues, nodes',N,P,low,len(X),a,nodes,flush=True)
            return
    raise AssertionError

if __name__=='__main__':
    assert __debug__
    for N in [100,150,200,300,400,500,700]:
        audit(N)
