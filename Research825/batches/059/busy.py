"""ID 347. Exact counts for a necessary directed reachability sieve."""
from functools import lru_cache
from itertools import product,combinations
from math import factorial

@lru_cache(None)
def escape(d,k,b=0):
    # k good external targets, b bad external targets
    n=len(d)
    value=(n+k+b)**sum(d)
    for j in range(1,n+1):
        for S in combinations(range(n),j):
            rem=tuple(x for i,x in enumerate(d) if i not in S)
            value-=(j+b)**(sum(d)-sum(rem))*escape(rem,k,b+j)
    return value

@lru_cache(None)
def good(n,symbol):
    assert n>=1
    # one terminal at start, or elsewhere. Start-0 cannot loop.
    full=(2,)*(n-1)
    count=symbol*(n-1)*escape(full,1)
    if n>1:
        count+=(n-1)*n*(escape(full,1)-escape((1,)+(2,)*(n-2),1))
    for k in range(1,n):
        count-=len(list(combinations(range(1,n),k-1)))*good(k,symbol)*escape((2,)*(n-k),k)
    return count

def brute(n,symbol):
    cnt=0
    for t in range(1,2*n):
        if t%2!=symbol:
            continue
        for u in product(range(n),repeat=2*n-1):
            m=u[:t]+(n,)+u[t:]
            if m[0]==0:
                continue
            forward={0}
            reverse={n}
            for _ in range(n):
                forward|={q for i,q in enumerate(m) if i//2 in forward}
                reverse|={i//2 for i,q in enumerate(m) if q in reverse}
            cnt+=len(forward)==len(reverse)==n+1
    return cnt


for n in range(1,7):
    g=[good(n,s) for s in (0,1)]
    if n<=3:
        assert all(brute(n,s)==g[s] for s in (0,1))
    u=2*n-1
    # At least one blank rule writes 1, and both directions are present.
    labelled=sum(g[s]*(2**u-2**(n-s))*(2**u-2) for s in (0,1))
    orbits,r=divmod(labelled,2*factorial(n-1))
    assert r==0
    print("347 states, target assignments by halt symbol, labelled, orbits",n,g,labelled,orbits)
