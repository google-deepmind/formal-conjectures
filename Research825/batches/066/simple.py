"""ID 380. Binary transvections. Row i of a matrix is stored as a bit mask."""
from itertools import product
from math import prod
from collections import Counter

def identity(d):
    return tuple(1<<i for i in range(d))

def apply(rows,word):
    rows = list(rows)
    for src,dst in word:
        rows[dst] ^= rows[src]
    return tuple(rows)

def fanout(edges,mask):
    # Tree rooted at 0, parent before child.
    first = [(a,b) for a,b in edges if a==0]
    later = [(a,b) for a,b in edges if a!=0]
    P = later+[(a,b) for a,b in reversed(later) if not (mask>>b)&1]
    return P[::-1]+first+P+[(a,b) for a,b in first if not (mask>>b)&1]

def trees(d):
    e = identity(d)
    checked = longest = 0
    for parent in product(range(d),repeat=d-1):
        order = [0]
        edges = []
        for v in order:
            for i,p in enumerate(parent,1):
                if p==v:
                    order.append(i)
                    edges.append((p,i))
        if len(order)!=d:
            continue
        for mask in range(0,1<<d,2):
            word = fanout(edges,mask)
            assert len(word)<=4*(d-1)
            assert apply(e,word)==tuple(x^((mask>>i)&1) for i,x in enumerate(e))
            checked += 1
            longest = max(longest,len(word))
    assert checked == d**(d-2)*2**(d-1)
    print('trees with targets, fixed root',d,checked,longest)

def cycle(d):
    edges = [(i,(i+1)%d) for i in range(d)]
    e = identity(d)
    dist = {e:0}
    queue = [e]
    for g in queue:
        for edge in edges:
            h = apply(g,[edge])
            if h not in dist:
                dist[h]=dist[g]+1
                queue.append(h)
    assert len(dist)==prod(2**d-2**i for i in range(d))
    longest = 0
    for g in queue:
        cur = g
        length = 0
        for j in range(d):
            def add(src,mask):
                nonlocal cur,length
                word = fanout(edges[:-1],sum(((mask>>((i+src)%d))&1)<<i for i in range(d)))
                cur = apply(cur,[((a+src)%d,(b+src)%d) for a,b in word])
                length += len(word)
            if not (cur[j]>>j)&1:
                add(next(i for i in range(j+1,d) if (cur[i]>>j)&1),1<<j)
            add(j,sum(1<<i for i in range(d) if i!=j and (cur[i]>>j)&1))
        assert cur==e and dist[g]<=length<=8*d*(d-1)
        longest=max(longest,length)
    print('cycle d, size, diameter, max constructed cost',d,len(dist),max(dist.values()),longest)
    print('distance histogram',sorted(Counter(dist.values()).items()))

for d in range(3,7):
    trees(d)
for d in [3,4]:
    cycle(d)

# H stabilizes the first two coordinate vectors' span in dimension four.
def parabolic():
    from itertools import permutations
    V = [(u,v) for u,v in permutations(range(1,4),2)]
    H = {(u+4*x,v+4*y,4*a,4*b) for u,v in V for a,b in V
         for x in range(4) for y in range(4)}
    assert len(H)==576
    def times(A,B):
        out=[]
        for row in A:
            productrow=0
            for i,z in enumerate(B):
                if row>>i&1:
                    productrow ^= z
            out.append(productrow)
        return tuple(out)
    g=(1,4,2,8)
    double = {times(x,y) for x in {times(h,g) for h in H} for y in H}
    assert len(double)==18*len(H)
    cube = H | double | {times(g,times(h,g)) for h in H}
    assert len(cube)<=20*len(H)<20160
    print('parabolic |H|, |HgH|, |A^3|',len(H),len(double),len(cube))

    # Instead, every word of length 4 either uses at most one g,
    # or starts/ends with g after reducing adjacent H factors.
    fourth = cube | {times(g,h) for h in cube} | {times(h,g) for h in cube}
    assert len(fourth)<20160
    # Fifth power contains H g H g H: saturate fourth by right H-cosets.
    fifth=set()
    for x in fourth:
        if x not in fifth:
            fifth.update(times(x,h) for h in H)
    assert len(fifth)==20160
    print('parabolic |A^4|, |A^5|',len(fourth),len(fifth))

parabolic()
