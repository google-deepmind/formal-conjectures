"""099. Exact open-segment tests and clique counts."""
from itertools import combinations
from functools import lru_cache

def blocked(a,b,c):
    x,y=b[0]-a[0],b[1]-a[1]
    u,v=c[0]-a[0],c[1]-a[1]
    return x*v==y*u and 0<x*u+y*v<x*x+y*y

def census(m):
    ts=list(range(-m,m+1))
    pt=[(t,t**3) for t in ts]
    n=len(ts)
    adj=[0]*n
    pairs=0
    for i,j in combinations(range(n),2):
        bad=[ts[k] for k in range(n) if blocked(pt[i],pt[j],pt[k])]
        r=-ts[i]-ts[j]
        assert bad==([r] if ts[i]<r<ts[j] else [])
        if bad:
            assert ts[i]*ts[j]<0
            pairs+=1
        else:
            adj[i]|=1<<j
            adj[j]|=1<<i
    @lru_cache(None)
    def count(s,k):
        if k==0:
            return 1
        if s.bit_count()<k:
            return 0
        i=s.bit_length()-1
        return count(s^(1<<i),k)+count(s&adj[i],k-1)
    whole=(1<<n)-1
    assert count(whole,2)+pairs==n*(n-1)//2
    print('099 n, blocked, visible cliques sizes 3, 5, 6, 8', n,pairs,
          *(count(whole,k) for k in (3,5,6,8)))

def chord_test():
    tested=0
    for a,b,c in combinations(range(-15,16),3):
        F=lambda t:(t-a)*(t-b)*(t-c)
        diff=lambda t:(t-b)*(t-c)+(t-a)*(t-c)+(t-a)*(t-b)
        for u,v,w in [(a,b,c),(a,c,b),(b,c,a)]:
            assert F(u)==F(v)==F(w)==0
            assert (diff(u)*diff(v)>0)==(u<w<v)
            tested+=1
    print('099 derivative sign checks',tested)

for m in (3,5,10,20,40):
    census(m)
chord_test()
