"""ID 322. Check all odd primes through 300000 against a signed triple identity."""
from collections import Counter

limit=300000
factors=[[] for _ in range(limit+1)]
for q in range(2,limit+1):
    if not factors[q]:
        for n in range(q,limit+1,q):
            factors[n].append(q)

def primitive(a,p):
    return int(a%p!=0 and all(pow(a,(p-1)//q,p)!=1 for q in factors[p-1]))

def direct(a,p):
    x=1
    for t in range(1,p):
        x=x*a%p
        if x==1:
            return int(t==p-1)
    return 0

primes=[p for p in range(3,limit+1,2) if factors[p]==[p]]
print("322 odd primes",len(primes))
for c in [2,6,18,50,98,162]:
    cnt=Counter()
    for p in primes:
        triple=(c,-c,-c*c)
        bits=tuple(primitive(a,p) for a in triple)
        if p<=500:
            assert bits==tuple(direct(a,p) for a in triple)
        u,v,w=bits
        assert w==u^v
        assert not w or p%4==3
        assert not u*v or p%4==1
        cnt[bits]+=1
    print("322 base",c,"counts 000 011 101 110",*(cnt[k] for k in sorted(cnt)))
    assert set(cnt)=={(0,0,0),(0,1,1),(1,0,1),(1,1,0)}
assert tuple(primitive(a,2) for a in (3,-3,-9))==(1,1,1)
