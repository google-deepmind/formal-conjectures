"""ID 374. Interval transfer by addition-only zeta sweeps and packed integer columns."""
from functools import lru_cache

def extend(F,k):
    return [a | (b<<(1<<k)) for a in F for b in F if a&b==a]

def calc(k,F,weighted):
    @lru_cache(None)
    def transfer(t):
        # The restrictions of all ambient upsets exhaust the upsets of T.
        U=sorted({x&t for x in F})
        index={x:i for i,x in enumerate(U)}
        s=len(U)
        edges=[]
        rem=t
        while rem:
            bit=rem&-rem
            rem^=bit
            # Descending masks add upper elements first.
            b=bit
            edges.extend((index[x^b],i) for i,x in enumerate(U)
                         if x&b and (x^b) in index)
        edges.reverse()
        w=[x.bit_count() if weighted else 0 for x in U]
        width=1+6*((s-1).bit_length()+max(w))
        r=[1<<(i*width) for i in range(s)]
        for _ in range(3):
            for i,j in edges:
                r[j]+=r[i]
            if weighted:
                r=[v<<a for v,a in zip(r,w)]
            for i,j in reversed(edges):
                r[i]+=r[j]
            if weighted:
                r=[v<<a for v,a in zip(r,w)]
        mask=(1<<width)-1
        return sum((v>>(i*width))&mask for i,v in enumerate(r))
    total=0
    count=0
    for a in F:
        for b in F:
            if a&b==a:
                count+=1
                total+=transfer(a^b)<<(7*a.bit_count()+b.bit_count() if weighted else 0)
    return total,count,transfer.cache_info().currsize

F=[0,1]
known=[2,3,6,20,168,7581,7828354,2414682040998]
prev={}
for k in range(5):
    m,c,t=calc(k,F,False)
    g,cc,tt=calc(k,F,True)
    assert (c,t)==(cc,tt) and c==known[k+1] and m==known[k+3]
    if k<=2:
        direct=F
        for i in range(k,k+3):
            direct=extend(direct,i)
        assert len(direct)==m and sum(1<<x.bit_count() for x in direct)==g
    if k:
        # Independent B2 splitting on the preceding target dimension.
        total=0
        for a in F:
            for b in F:
                if a&b==a:
                    mid=sum(1<<x.bit_count() for x in F if a&x==a and x&b==x)
                    total+=mid**2<<(a.bit_count()+b.bit_count())
        assert prev[k+2]==total
    prev[k+3]=g
    print('n, intervals, residuals, M, weighted',k+3,c,t,m,g)
    if k<4:
        F=extend(F,k)
