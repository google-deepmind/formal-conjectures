"""ID 056: exact arithmetic only. Python 3.10+."""
from itertools import combinations
from math import comb,isqrt

def masks(p):
    for n in range(1,p+1):
        for rest in combinations(range(1,p),n-1):
            yield (0,)+rest

def container(p,T,U):
    # delta = 1/3, using U as the chosen probe set.
    D=set()
    S=[]
    for t in T:
        Y={(t-u)%p for u in U}
        if 3*len(Y-D)>=len(U):
            S.append(t)
            D.update(Y)
    B={x for x in range(p) if 3*sum((x-u)%p in D for u in U)>=2*len(U)}
    assert set(T)<=B and 2*len(B)<=3*len(D) and len(S)*len(U)<=3*len(D)
    assert D=={(s-u)%p for s in S for u in U}

def test(p):
    k=isqrt(p)
    full=(1<<p)-1
    count=0
    for B in masks(p):
        for U in masks(p) if p<=7 else [(0,1,2)]:
            container(p,B,U)
        shifts=[sum(1<<((x+b)%p) for b in B) for x in range(p)]
        masses=[0]*(p+1)
        for A in masks(p):
            y=0
            for a in A:
                y |= shifts[a]
            if y!=full:
                continue
            masses[len(A)]+=1
            if len(A)==k:
                count+=1
                e=k*len(B)-p
                r=[0]*p
                s=[0]*p
                for a in A:
                    for b in B:
                        r[(a+b)%p]+=1
                        s[(b-a)%p]+=1
                assert sum((u-1)**2 for u in r)==sum((u-1)**2 for u in s)
                assert sum(max(u-1,0) for u in s)*2<=e*(e+1)
                L=max(sum((x-a)%p in A for a in A) for x in range(p))
                assert 2*k<=L*e*(e+1)
        # Each successful j-set has j translates counted with multiplicity at 0.
        assert all(masses[j]*p%j==0 for j in range(1,p+1))
        mass=sum((masses[j]*p//j)*k**j*(p-k)**(p-j) for j in range(1,p+1))
        h=len(B)
        assert mass**h <= (p**h-(p-k)**h)**p
    print('056 modulus, normalized successful pairs',p,count)

if __name__=='__main__':
    assert __debug__
    for p in (5,7,11):
        test(p)
    cases=[]
    for k in range(100,200):
        p=k*(k+1)-1
        if all(p%i for i in range(2,k+1)):
            assert isqrt(p)==k and k*(101*k//100)==p+1
            assert p*comb((p-1)//2,k//2)*10**110 < comb(p,k)
            assert {(x+j*k)%p for x in range(k) for j in range(k+1)}==set(range(p))
            cases.append(p)
    print('056 excess-one primes with 0 < probability < 10^-110',cases)
