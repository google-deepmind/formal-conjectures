"""Grimm, explicit prime-power owners and residual matching. Python 3."""
from math import isqrt
from itertools import combinations
from collections import Counter

N=1_000_000
div=[0]*(N+1)
for p in range(2,isqrt(N)+1):
    if div[p]==0:
        for x in range(p*p,N+1,p):
            if not div[x]:
                div[x]=p

def fac(x):
    out={}
    while x>1:
        p=div[x] or x
        out[p]=1
        while x%p==0:
            x//=p
            out[p]*=p
    return out

def matching(A):
    owners={}
    def augment(i,seen):
        for p in A[i]:
            if p not in seen:
                seen.add(p)
                if p not in owners or augment(owners[p],seen):
                    owners[p]=i
                    return True
        return False
    for i in A:
        if not augment(i,set()):
            return None
    return {i:p for p,i in owners.items()}

stats=Counter()
examples={}
def run(q,r):
    D=r-q-2
    block=range(q+1,r)
    A={x:fac(x) for x in block}
    assert D>=0 and all(div[x] for x in block)
    if len(set(max(P) for P in A.values()))<len(A):
        stats['largest label collision']+=1
        examples.setdefault('largest label collision',(q,r))
    high={x:[p for p,v in f.items() if v>D] for x,f in A.items()}
    exception=[x for x in block if not high[x]]
    if not exception:
        kind='no exception'
    else:
        reserved={ps[0] for ps in high.values() if len(ps)==1}
        if len(exception)==1:
            x=exception[0]
            options=set(A[x])-reserved
            kind='single free' if options else 'single blocked'
            if not options:
                for p in A[x]:
                    m=p
                    while m<=D:
                        m*=p
                    assert (r-1)//m-q//m>=1
                    assert any(high[y]==[p] and y%m==0 for y in block)
        else:
            kind='multiple'
    stats[kind]+=1
    examples.setdefault(kind,(q,r,exception))
    # Restricted Hall test including the worst owner subset for each T.
    for j in range(1,len(exception)+1):
        for T in combinations(exception,j):
            stats['exception subsets']+=1
            U=set().union(*(A[x].keys() for x in T))
            blocked=[y for y,H in high.items() if H and set(H)<=U]
            assert len(U)>=len(T)+len(blocked)
            if len(U)==len(T)+len(blocked):
                stats['tight exception subsets']+=1
                examples.setdefault('tight',(q,r,T,sorted(U),blocked))
    # Match the exceptions first, avoiding one reserved high prime per owner.
    taken={x:ps[0] for x,ps in high.items() if ps}
    assert len(set(taken.values()))==len(taken)
    if len(exception)==1 and options:
        p=min(options)
        taken={x:next(t for t in ps if t!=p) for x,ps in high.items() if ps}
    free=matching({x:sorted(set(A[x])-set(taken.values())) for x in exception})
    if free is None:
        stats['needed full matching under these choices']+=1
        proof=matching(A)
        examples.setdefault('full matching',(q,r,exception,proof))
    else:
        proof={**taken,**free}
    assert proof is not None and set(proof)==set(A)
    assert len(set(proof.values()))==len(A)
    assert all(p>=2 and not div[p] and x%p==0 for x,p in proof.items())

q=3
for r in range(5,N+1,2):
    if not div[r]:
        run(q,r)
        q=r
assert matching({x:fac(x) for x in [6,8,9]}) is None and not div[7]
print('444 last endpoint',q,'runs',sum(stats[k] for k in ['no exception','single free','single blocked','multiple']))
print('444 counts',dict(sorted(stats.items())))
print('444 first examples',dict(sorted(examples.items())))
