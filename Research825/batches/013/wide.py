"""ID 067. Exact wide-window minima for an adversarial algebraic family."""
from collections import defaultdict
from itertools import product
from math import isqrt, prod

def run(N):
    upper=2*isqrt(N)+2
    assert upper**100>=N**52
    primes=[p for p in range(2,upper)
            if N**51<=p**100<N**52 and all(p%d for d in range(2,isqrt(p)+1))]
    roots=[[x for x in range(p) if x*(x*x+1)%p==0] for p in primes]
    assert all(len(R)==(3 if p%4==1 else 1) for p,R in zip(primes,roots))
    options=[[set(range(a or p,N+1,p)) for a in R] for p,R in zip(primes,roots)]
    # Retain exact sizes and overlap masks, omitting only sites unique across all options.
    sites=defaultdict(list)
    for i,grp in enumerate(options):
        for j,S in enumerate(grp):
            for x in S:
                sites[x].append((i,j))
    assert max(map(len,sites.values()))<=4
    masks=[[0]*len(grp) for grp in options]
    n_shared=0
    for occ in sites.values():
        if len(occ)>1:
            for i,j in occ:
                masks[i][j]|=1<<n_shared
            n_shared+=1
    best=N+1
    visits=0
    def search(i,used,total,path):
        nonlocal best,witness,visits
        if i==len(primes):
            visits+=1
            if total<best:
                best,witness=total,path
            return
        for j,Y in enumerate(masks[i]):
            search(i+1,used|Y,total+len(options[i][j])-(used&Y).bit_count(),path+(j,))
    witness=None
    search(0,0,0,())
    assert visits==prod(map(len,roots))
    residues=[R[j] for R,j in zip(roots,witness)]
    assert best==len(set().union(*(G[j] for G,j in zip(options,witness))))
    if N<=500000:
        assert best==min(len(set().union(*C)) for C in product(*options))
    I=sum(N//p for p in primes)
    assert 4*best>=I and N*N+1<min(primes)**4
    assert best<=I # all zero is feasible
    print('067 N, primes, assignments, algebraic minimum, zero choice, multiplicity bound',
          N,len(primes),visits,best,I,(I+3)//4)
    print('067 nonzero witness residues',[(p,a) for p,a in zip(primes,residues) if a])

if __name__=='__main__':
    assert __debug__
    for N in [30000,100000,500000,1000000]:
        run(N)
