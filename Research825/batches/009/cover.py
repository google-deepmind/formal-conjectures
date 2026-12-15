"""ID 050. Exact connected search and the long-progression residue formula."""
from itertools import product, combinations
from math import lcm


def short(N,k):
    if not N or not k:
        return 0
    best=len({i*d for d in range(1,N+1) for i in range(k)})
    seen=set()
    def visit(A,free):
        nonlocal best
        if len(A)>=best:
            return
        if not free:
            best=len(A)
            return
        key=(A,free)
        if key in seen:
            return
        seen.add(key)
        for d in free:
            for a in {x-i*d for x in A for i in range(k)}:
                B=A.union(a+i*d for i in range(k))
                if len(B)<best:
                    visit(B,free-{d})
    visit(frozenset(i*N for i in range(k)),frozenset(range(1,N)))
    return best


def lines(N,r):
    """Pairs (slope, intercept) at k=hL+r, h>=2."""
    L=lcm(*range(1,N+1))
    out={}
    for b in product(*(range(d) for d in range(1,N+1))):
        used=[False]*L
        slope=offset=0
        for d in range(N,0,-1):
            flags=[int(not used[t]) for t in range(b[d-1],L,d)]
            for t in range(b[d-1],L,d):
                used[t]=True
            m=sum(flags)
            slope+=d*m
            q,s=divmod(r,len(flags))
            cost=low=sum(flags[:s])
            for i,v in enumerate(flags):
                cost+=flags[(i+s)%len(flags)]-v
                low=min(low,cost)
            offset+=q*m+low
        out[slope]=min(out.get(slope,N*L),offset)
    return out


def answer(N,k):
    if not N or not k:
        return 0
    L=lcm(*range(1,N+1))
    h,r=divmod(k,L)
    if h<2:
        return short(N,k)
    return min(h*s+c for s,c in lines(N,r).items())


def direct(N,k):
    # Independent exhaustive enumeration of near-centred starts modulo L.
    L=lcm(*range(1,N+1))
    ranges=[range(-(d*k//2),L-(d*k//2)) for d in range(1,N+1)]
    return min(len({x+i*d for d,x in enumerate(a,1) for i in range(k)})
               for a in product(*ranges))


def small(N,k):
    # Independent subset enumeration in the connected diameter window.
    D=(k-1)*N*(N+1)//2
    for m in range(1,D+2):
        for rest in combinations(range(1,D+1),m-1):
            A={0,*rest}
            if all(any(all(x+d*i in A for i in range(k)) for x in A)
                   for d in range(1,N+1)):
                return m


if __name__=="__main__":
    assert __debug__ and answer(0,7)==answer(7,0)==0
    assert answer(7,1)==1
    assert min(lines(4,2).values())==3 and answer(4,2)==4
    for N in range(1,6):
        vals=[short(N,k) for k in range(2,6)]
        print("Green37 N, minima k=2..5",N,vals,flush=True)
        for k in range(2,6):
            if (k-1)*N*(N+1)//2<=16:
                assert vals[k-2]==small(N,k)
    for N in range(1,7):
        L=lcm(*range(1,N+1))
        S=sum(max(d for d in range(1,N+1) if t%d==0) for t in range(L))
        intercepts=[]
        for r in range(L):
            v=lines(N,r)
            assert min(v)==S
            assert min(2*s+c for s,c in v.items())==2*S+v[S]
            assert min(2*L*s+c for s,c in v.items())==2*L*S+v[S]
            if N<=3:
                assert direct(N,2*L+r)==answer(N,2*L+r)
            intercepts.append(v[S])
        print("Green37 N, L, increment, offsets",N,L,S,intercepts,flush=True)
