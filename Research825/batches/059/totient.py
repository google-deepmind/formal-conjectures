"""ID 349. Exact arithmetic for factorial multiples and simultaneous toggles."""
from math import factorial, isqrt, prod

def primes(N):
    return [p for p in range(2,2*N) if all(p%d for d in range(2,isqrt(p)+1))]

def phi(n,ps):
    t=n
    for p in ps:
        if n%p==0:
            t=t//p*(p-1)
            while n%p==0:
                n//=p
    assert n==1
    return t

def eligible(n,q,N,ps):
    if n%(q*q)==0:
        return False
    r=(q-1)//2
    return n%q==0 or r<=N//2 or r not in ps or n%(r*r)==0

def test(N,repeated,single):
    ps=primes(N)
    n=factorial(N)*prod(single)*prod(q*q for q in repeated)
    target=phi(n,ps)
    Q=[q for q in ps if q>N and eligible(n,q,N,ps)]
    values=[n]
    for q in Q:
        a,b=(q-1,q) if n%q==0 else (q,q-1)
        assert all(m%b==0 for m in values)
        values+= [m//b*a for m in values]
    assert len(set(values))==2**len(Q)
    assert all(phi(m,ps)==target and n*N**len(Q)<=m*(N+1)**len(Q)
               and m*N**len(Q)<=n*(N+1)**len(Q) for m in values)
    print('349 N, k, smaller, larger, total',N,len(Q),sum(m<n for m in values),
          sum(m>n for m in values),len(values))

test(64,[],[])
test(64,[],[67,73,83,97,103,107,113])
test(64,[67,73,107],[71,79,113])
test(64,[],[q for q in primes(64) if q>64])
n=factorial(64)
assert n%82==0
assert phi(n//82*83,primes(64))*40==phi(n,primes(64))*41
for N in (100,1000,10000):
    ps=primes(N)
    setps=set(ps)
    Q=[q for q in ps if q>N and ((q-1)//2<=N//2 or (q-1)//2 not in setps)]
    assert factorial(N)%(prod(q-1 for q in Q)*prod(p for p in ps if p<=N))==0
    print('349 simultaneous factorial support',N,len(Q))
