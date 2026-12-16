"""ID 066. Exhaustive half-set tests and exact overlap budgets."""
from itertools import combinations
from math import gcd, isqrt

def length(p):
    # Least integer strictly greater than p^(49/100).
    return next(i for i in range(1,p+1) if i**100>p**49)

def orbit_test(p):
    k=p//2
    L=length(p)
    seen=set()
    worst=badmax=0
    reps=0
    for tup in combinations(range(2,p),k-2):
        A=(0,1,*tup)
        if A in seen:
            continue
        reps+=1
        for a in A:
            for b in A:
                if a!=b:
                    u=pow(b-a,-1,p)
                    seen.add(tuple(sorted((x-a)*u%p for x in A)))
        gs=[]
        repair=[]
        t=(L+1)//2
        var=0
        for n in range(1,k+1):
            B=sorted(n*x%p for x in A)
            gaps=[y-x-1 for x,y in zip(B,B[1:]+[B[0]+p])]
            gs.append(max(gaps))
            repair.append(sum(g//L for g in gaps))
            window=[0]*p
            for b in B:
                for j in range(t):
                    window[(b-j)%p]+=1
            q=sum((p*v-k*t)**2 for v in window)
            assert q>=repair[-1]*(L-t+1)*(k*t)**2
            var+=2*q
        assert var==p*t*k*(p-k)*(p-t)
        assert min(repair)*(p-1)*k*t*(L-t+1)<=p*(p-k)*(p-t)
        if min(gs)>worst:
            worst=min(gs)
            witness=A
        badmax=max(badmax,2*sum(g>=L for g in gs))
    print('066 p L orbits worst best-gap witness max-bad',p,L,reps,worst,witness,badmax)

def ratio_test(p,L):
    h=L-1
    assert 2*h*h<p
    extra={}
    for b in range(1,L):
        for a in range(-h,h+1):
            if a and gcd(a,b)==1:
                r=a*pow(b,-1,p)%p
                assert r not in extra
                extra[r]=h//max(abs(a),b)
    assert sum(extra.values())==2*h*h
    for r in range(1,p):
        hits={}
        for i in range(L):
            for j in range(L):
                x=(i-r*j)%p
                hits[x]=hits.get(x,0)+1
        assert max(hits.values())==1+extra.get(r,0)
    print('066 p L sum of excess overlaps',p,L,sum(extra.values()))

if __name__=='__main__':
    assert __debug__
    for p in [5,7,11,13,17,19,23]:
        orbit_test(p)
    for p in [17,43,101,251,509,1009]:
        ratio_test(p,1+isqrt((p-1)//2))
