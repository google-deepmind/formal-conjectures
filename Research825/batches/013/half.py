"""070. Exact prime sieve, direct witness and equal-block interval search."""
from math import isqrt
from bisect import bisect_left

def primes(B):
    flags=bytearray([1])*(B+1)
    for d in range(2,isqrt(B)+1):
        if flags[d]:
            flags[d*d::d]=bytes((B-d*d)//d+1)
    return [p for p in range(2,B+1) if flags[p]]

def threshold(p):
    x,y=0,p**2
    while y-x>1:
        z=(x+y)//2
        if p**10<z**9:
            y=z
        else:
            x=z
    assert (y-1)**9<=p**10<y**9
    return y

def peak(P,i,w,D):
    # Number of eligible primes among P[:i+1] at each possible displacement.
    events={}
    j=bisect_left(P,4*w-1,0,i+1)
    base=i+1-j
    for p in P[bisect_left(P,2*w-1):j]:
        r=(p+1)//2-w
        for c in range(p,D+r+1,p):
            a,b=c-r,c+r+1
            events[a]=events.get(a,0)+1
            events[b]=events.get(b,0)-1
    best=cur=base
    d=w
    for t in sorted(events):
        if t>D:break
        cur+=events[t]
        if cur>best:
            best=cur
            d=t
    return best,d

def first(P):
    record=0
    for i in range(999,len(P)-1):
        n=threshold(P[i])
        w=n//20+1
        D=threshold(P[i+1])-1-w
        b,d=peak(P,i,w,D)
        if b>=1000:
            # Tighten the optimistic domain if necessary.
            for N in range(n,threshold(P[i+1])):
                w=N//20+1
                b,d=peak(P,i,w,N-w)
                if b>=1000:
                    return P[i],N,w,b,d,record
        record=max(record,b)
    raise AssertionError

if __name__=='__main__':
    assert __debug__
    P=primes(112000)
    a=[p for p in P if p>100000][:1000]
    assert len(a)==1000 and a[-1]==111697 and 112000**10<420000**9
    assert all(0<=36000-j*(p-100000)<=49999-j*(p-100000)<=p//2
               for p in a for j in range(4))
    assert 4*14000*10>420000
    print('070 large witness, prime count, endpoint, guaranteed survivors',len(a),a[-1],4*14000)
    found=first(P)
    assert found==(15227,44397,2220,1000,6653,999)
    print('070 first two-block sweep, pmax N width count shift prior peak',found)
    b,N,w,_,d,_=found
    S=set(range(1,w+1))|set(range(d+1,d+w+1))
    assert min(S)==1 and max(S)<=N and 10*len(S)>N and b**10<N**9
    A=[p for p in P if 5923<=p<=b]
    assert len(A)==1000 and all(p<q for p,q in zip(A,A[1:]))
    # No reliance on the sweep formula or sieve for the direct certificate.
    assert all(all(p%i for i in range(2,isqrt(p)+1)) for p in A)
    current=set(range(1,N+1))
    for p in A:
        image={x%p for x in S}
        forbid=set(sorted(set(range(p))-image)[:p//2])
        assert len(forbid)==p//2
        current={x for x in current if x%p not in forbid}
    assert S<=current
    print('070 direct, protected size, actual survivors',len(S),len(current))
