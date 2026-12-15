"""Independent, labeled, connected-graph tests for WOW 84, 111, 384b, 434d and 434e."""
from itertools import combinations
from collections import Counter
def check(n):
    E=list(combinations(range(n),2))
    V=(1<<n)-1
    bits=[[i for i in range(n) if s>>i&1] for s in range(V+1)]
    counts=Counter()
    for mask in range(1<<len(E)):
        g=[0]*n
        for b,(i,j) in enumerate(E):
            if mask>>b&1:
                g[i] |= 1<<j
                g[j] |= 1<<i
        def extend(s):
            t=s
            for i in bits[s]:
                t |= g[i]
            return t
        def ecc(s):
            r=0
            while s != V:
                q=extend(s)
                if q==s: return -1
                s=q
                r+=1
            return r
        if ecc(1)<0: continue
        ev=[ecc(1<<i) for i in range(n)]
        C=sum(1<<i for i in range(n) if ev[i]==min(ev))
        B=sum(1<<i for i in range(n) if ev[i]==max(ev))
        e=ecc(C)
        left=extend(B)
        c=0
        while left:
            s=left & -left
            while True:
                q=extend(s)&left
                if s==q: break
                s=q
            c+=1
            left ^= s
        alpha=[0]*(V+1)
        ind=n
        d=0
        for s in range(1,V+1):
            v=bits[s][0]
            t=s^(1<<v)
            alpha[s]=max(alpha[t],1+alpha[t & ~g[v]])
            if alpha[s]==len(bits[s]) and extend(s)==V:
                ind=min(ind,len(bits[s]))
            d=max(d,len(bits[s])-1-max((g[i]&s).bit_count() for i in bits[s]))
        assert max(e,c)+ind <= d+2
        delta=min(x.bit_count() for x in g)
        # A tree is connected and has exactly order minus one edges.
        def induced_tree(s):
            if sum((g[i]&s).bit_count() for i in bits[s])!=2*(len(bits[s])-1):
                return False
            t=s & -s
            while t!=(q:=extend(t)&s):
                t=q
            return t==s
        assert any(len(bits[s])*delta >= 2*min(ev) and induced_tree(s)
                   for s in range(V,0,-1))
        triangle_counts={sum((g[j]&v).bit_count() for j in bits[v])//2 for v in g}
        assert any(2*len(bits[s])>=len(triangle_counts) and
                   all((g[i]&~s).bit_count()>=2 for i in bits[s]) for s in range(V,0,-1))
        nbrs=0
        for i,z in enumerate(g):
            if z.bit_count()==delta: nbrs |= V & ~z & ~(1<<i)
        S=sum(alpha[z]-1 for z in g)
        assert S*nbrs.bit_count()>n*(alpha[V]-2)
        counts['connected']+=1
        counts['434d sharp']+=int(c+ind==d+2)
        counts['434e sharp']+=int(e+ind==d+2)
    print(n,dict(counts))
    return counts['connected']
if __name__=='__main__':
    assert __debug__
    for n,count in [(4,38),(5,728),(6,26704)]:
        assert check(n)==count
