"""ID 384. Integer products certify log ratios without evaluating a logarithm."""
from math import prod, isqrt

N = 2**19+4
spf = list(range(N+1))
for p in range(2,isqrt(N)+1):
    if spf[p] == p:
        for i in range(p*p,N+1,p):
            if spf[i] == i:
                spf[i] = p

def rad(n):
    ds = [(1,1)]
    while n>1:
        p = spf[n]
        ds += [(p*d,-u) for d,u in ds]
        while n%p == 0:
            n //= p
    return ds

def join(v):
    if len(v)<64:
        return prod(v)
    k=len(v)//2
    return join(v[:k])*join(v[k:])

for j in range(2,7):
    D = 2**j
    X = D**3
    numer, denom = [[],[]],[[],[]]
    count = hits = powers = 0
    exact = []
    for p in range(X+1,2*X+1):
        if spf[p]!=p:
            continue
        count += 1
        n = p+4
        if spf[n]==n:
            hits += 1
            assert p%6==1 and (p+2)%3==0
        q,t = spf[n],n
        while t%q==0:
            t //= q
        if t==1:
            exact.append(q)
            powers += int(n!=q)
        for d,u in rad(n):
            i = int(d>D)
            numer[i].append(D if u==1 else d)
            denom[i].append(d if u==1 else D)
    a,c = map(join,numer)
    b,d = map(join,denom)
    assert a*c == b*d*join(exact) and a>b
    # For 2^k <= x < 2^(k+1), the bit length encloses log base 2.
    e=join(exact).bit_length()-1
    t=a.bit_length()-b.bit_length()
    if t>1 and 100*e//(t+1) == 100*(e+1)//(t-1):
        lo=100*e//(t+1)
    else:
        from math import gcd
        h=gcd(a,b)
        a,b=a//h,b//h
        ratio=join(exact)**100
        lo,hi=0,256
        assert a**hi>ratio*b**hi
        while hi-lo>1:
            mid=(lo+hi)//2
            if a**mid <= ratio*b**mid:
                lo=mid
            else:
                hi=mid
    print('384 X, D, prime starts, hits, higher powers, floor(100 total/small)',
          X,D,count,hits,powers,lo)
