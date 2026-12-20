"""ID 477. Circular-unit tests by direct multiplication. Python 3.8+."""
from math import isqrt
from collections import Counter


def prime(n):
    return n >= 2 and all(n%d for d in range(2, isqrt(n)+1))


def test(p):
    n=(p-1)//2
    g=next(a for a in range(2,p) if pow(a,n,p)==p-1 and
           all(pow(a,i,p) not in (1,p-1) for i in range(1,n)))
    lambdas={pow(g,2*j,p) for j in range(1,n)}
    assert len(lambdas)==n-1 and 1 not in lambdas
    trials=0
    survivors=[]
    for m in range(2,1000,2):
        q=m*p+1
        if not prime(q):
            continue
        trials+=1
        z=next(pow(a,m,q) for a in range(2,q) if pow(a,m,q)!=1)
        assert pow(z,p,q)==1 and z!=1
        s=[(pow(z,pow(g,i,p),q)-pow(z,p-pow(g,i,p),q))%q
           for i in range(n+1)]
        assert s[-1]==(-s[0])%q and all(s)
        u=[s[i+1]*pow(s[i],-1,q)%q for i in range(n)]
        for lam in sorted(lambdas):
            y=1
            r=1
            for v in u:
                y=y*pow(v,r,q)%q
                r=r*lam%p
            assert r==1 and y
            if pow(y,m,q)!=1:
                lambdas.remove(lam)
        if lambdas:
            survivors.append((q,sorted(lambdas)))
        else:
            return trials,q,survivors
    raise AssertionError((p,lambdas))


rows=[(p, *test(p)) for p in range(5,501) if prime(p)]
print('477 primes, characters',len(rows),sum((p-3)//2 for p,*_ in rows))
print('trials histogram',sorted(Counter(t for _,t,_,_ in rows).items()))
print('largest successful auxiliary prime',max(q for _,_,q,_ in rows))
print('first incomplete test, subsequent success',next(r for r in rows if r[3]))
print('37, 157', [r for r in rows if r[0] in (37,157)])
