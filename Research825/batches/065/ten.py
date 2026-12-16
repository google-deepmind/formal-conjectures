"""ID 375. Exact fixed-upset counts for 2-, 3- and 5-subgroups of S_10."""
from functools import lru_cache
from itertools import product

def group(n,p):
    # Use one cyclic block rotation per level of each p-power block.
    gs=[]
    start=0
    while start<n:
        size=1
        while size*p<=n-start:
            size*=p
        h=1
        while h<size:
            g=list(range(n))
            g[start:start+p*h]=g[start+h:start+p*h]+g[start:start+h]
            gs.append(tuple(g))
            h*=p
        start+=size
    e=tuple(range(n))
    path={e:(0,)*len(gs)}
    queue=[e]
    for x in queue:
        for i,g in enumerate(gs):
            y=tuple(g[j] for j in x)
            v=list(path[x])
            v[i]=(v[i]+1)%p
            t=tuple(v)
            if y not in path:
                queue.append(y)
                path[y]=t
            assert path[y]==t
    assert len(queue)==p**sum(n//p**i for i in range(1,n+1))
    return gs,path

def elements(mask):
    while mask:
        l=mask&-mask
        yield l.bit_length()-1
        mask-=l

def grid():
    # 4 x 4 x 4 x 2 by four slices of 4 x 4 x 2
    pairs=[(i,j) for i in range(5) for j in range(i+1)]
    rows=[(0,0)]
    for h in range(4):
        rows=[(a*5+i,b*5+j) for a,b in rows for i,j in pairs
              if not h or (i<=a%5 and j<=b%5)]
    def mask(row):
        return sum(((1<<(a//5**(3-i)%5))-1)<<(4*i+16*j)
                   for j,a in enumerate(row) for i in range(4))
    states=list(map(mask,rows))
    assert len(set(states))==len(states)==1764
    idx={x:i for i,x in enumerate(states)}
    edges=[(idx[x^(1<<j)],i) for j in range(32) for i,x in enumerate(states)
           if x>>j&1 and x^(1<<j) in idx]
    v=[1]*len(rows)
    for _ in range(3):
        for i,j in edges:
            v[j]+=v[i]
    # Independent dense check via counts of middle pairs of a length-four chain.
    down=[sum(x&y==x for x in states) for y in states]
    up=[sum(x&y==y for x in states) for y in states]
    assert sum(v)==sum(d*u for x,d in zip(states,down) for y,u in zip(states,up) if x&y==x)
    return sum(v)

def fixed(gs,n):
    orbit={}
    reps=[]
    for x in range(1<<n):
        if x in orbit:
            continue
        i=len(reps)
        reps.append(x)
        orbit[x]=i
        queue=[x]
        for y in queue:
            for g in gs:
                z=sum(1<<g[j] for j in elements(y))
                if z not in orbit:
                    orbit[z]=i
                    queue.append(z)
    comp=[0]*len(reps)
    for i,x in enumerate(reps):
        y=x
        while True:
            j=orbit[y]
            comp[i]|=1<<j
            comp[j]|=1<<i
            if not y:
                break
            y=(y-1)&x
    if n==10 and len(reps)==128:
        # Check the quotient poset is the claimed grid, including all comparabilities.
        coords=[tuple((x>>j&7).bit_count() for j in (0,3,6))+(x>>9,) for x in reps]
        assert len(set(coords))==128
        for i,a in enumerate(coords):
            for j,b in enumerate(coords):
                assert bool(comp[i]>>j&1)==(all(u<=v for u,v in zip(a,b))
                                             or all(u>=v for u,v in zip(a,b)))
        return grid()
    @lru_cache(None)
    def count(mask):
        if not mask:
            return 1
        j=(mask&-mask).bit_length()-1
        return count(mask^(1<<j))+count(mask&~comp[j])
    result=count((1<<len(reps))-1)
    count.cache_clear()
    return result

def residue(n,p):
    gs,path=group(n,p)
    base=fixed(gs,n)
    sub=[]
    for c in product(range(p),repeat=len(gs)):
        if next((x for x in c if x),0)!=1:
            continue
        ker=[x for x,t in path.items() if sum(i*j for i,j in zip(c,t))%p==0]
        assert len(ker)*p==len(path)
        v=fixed(ker,n)
        assert (v-base)%p==0
        sub.append(v)
    total=base+sum(t-base for t in sub)
    if n==10:
        print(n,p,len(path),base,sub,total,total%(p*p))
    return total%(p*p)

for n,a in enumerate([2,3,6,20,168,7581,7828354,2414682040998,56130437228687557907788,
                      286386577668298411128469151667598498812366]):
    for p in ((2,) if n==8 else (2,3)):
        assert residue(n,p)==a%(p*p)
r4,r9=residue(10,2),residue(10,3)
g5,_=group(10,5)
f5=fixed(g5,10)
print('5-group',f5,'residue',f5%5)
print('mod 180', [t for t in range(180) if t%4==r4 and t%9==r9 and t%5==f5%5])
print('with external mod 210', [t for t in range(106,1260,210)
                               if t%4==r4 and t%9==r9 and t%5==f5%5])
