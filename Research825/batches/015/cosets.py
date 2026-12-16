"""Finite tests for 076–078, standard library only."""
from itertools import product, combinations
from functools import lru_cache
from math import comb

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def translate(x,t):
    return sum(1<<(i^t) for i in bits(x))

def plus(x,y):
    s=0
    for i in bits(y):
        s |= translate(x,i)
    return s

def flats(n):
    v=1<<n
    levels=[{1<<i for i in range(v)}]
    for _ in range(n):
        levels.append({x | translate(x,t) for x in levels[-1] for t in range(1,v)
                       if not (x & translate(x,t))})
    return levels

def dimension(levels,s):
    for d in reversed(range(1,len(levels))):
        if any(f & s == f for f in levels[d]):
            return d
    return 0

def check(n):
    v=1<<n
    full=(1<<v)-1
    levels=flats(n)
    # Independence polynomial, encoded at base 2^(v+1).
    radix=1<<(v+1)
    def evaluate(h):
        adj=[translate(h,i) for i in range(v)]
        @lru_cache(None)
        def poly(s):
            if not s:
                return 1
            x=s&-s
            return poly(s-x)+radix*poly((s-x)&~adj[x.bit_length()-1])
        return poly(full)
    counts=[evaluate(h<<1) for h in range(1<<(v-1))]
    for j in range(v-1):
        for h in range(len(counts)):
            if not h>>j&1:
                counts[h]-=counts[h|(1<<j)]
    direct=[0]*len(counts)
    for a in range(full+1):
        direct[(full^plus(a,a))>>1]+=radix**a.bit_count()
    assert direct==counts
    result=[n]*(v+1)
    for h,c in enumerate(counts):
        if c:
            d=dimension(levels,full^(h<<1))
            for k in range(v+1):
                if c%radix:
                    result[k]=min(result[k],d)
                c//=radix
    if n>=2:
        r=n//2
        m=(1<<(n-2*r))*sum(comb(2*r,i) for i in range(r))
        assert result[m]==n-2 and result[m+1]==n-1
    print('076 dimension, # distinct hole sets, guaranteed dimensions by size',n,sum(bool(x) for x in counts),result)

def label_test():
    # A colouring of F2^3, graph labelled by the three coordinate vectors.
    total=0
    for labels in product(range(3),repeat=8):
        cells=[sum(1<<j for j,t in enumerate(labels) if t==i) for i in range(3)]
        graph=sum(1<<(j+8*(1<<i)) for j,i in enumerate(labels))
        twice=plus(graph,graph)
        diag=0
        for a in cells:
            diag |= plus(a,a)
        assert twice&255==diag
        for i,j in combinations(range(3),2):
            assert (twice>>(8*((1<<i)+(1<<j))))&255==plus(cells[i],cells[j])
        total+=1
    print('077 graph label fibre checks',total)
    for k in (1,2,3):
        v=16
        count=0
        for a in range(1<<v):
            if plus(a,(1<<k)-1)==(1<<v)-1:
                assert a.bit_count()*2>=v
                count+=1
        print('077 normalized complements in dimension 4, K, covers',k,count)

def hadamard():
    for n in (1,4,16):
        rows=[sum(1<<j for j in range(n) if (i&j).bit_count()%2) for i in range(n)]
        centers=rows+[r^((1<<n)-1) for r in rows]
        radius=max(min((x^b).bit_count() for b in centers) for x in range(1<<n))
        assert (n-2*radius)**2>=n
        print('078 dimension, colours, exact covering radius, codimension obstruction',n,2*n,radius,n-2*radius)

if __name__=='__main__':
    for n in range(5):
        check(n)
    for r in range(1,51):
        pos=sum(comb(2*r,k) for k in range(2*r+1) if 2*r-2*k+(-1)**k>0)
        assert min(pos,4**r-pos)==sum(comb(2*r,k) for k in range(r))
    label_test()
    hadamard()
