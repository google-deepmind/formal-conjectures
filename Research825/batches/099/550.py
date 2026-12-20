"""Exponent certificates over the quadratic ring with u²=-3. No probable-prime acceptance."""
from math import gcd,isqrt,prod
primes=[n for n in range(2,1000) if all(n%d for d in range(2,isqrt(n)+1))]
def test(N,qs):
    def mul(z,w):
        a,b=z
        c,d=w
        return ((a*c-3*b*d)%N,(a*d+b*c)%N)
    def power(z,k):
        v=(1,0)
        while k:
            if k%2:v=mul(v,z)
            z=mul(z,z)
            k//=2
        return v
    todo=set(qs)
    witnesses=[]
    for t in range(1,100):
        if gcd(1+3*t*t,N)>1:continue
        inv=pow(1+3*t*t,-1,N)
        z=((1-3*t*t)*inv%N,2*t*inv%N)
        assert mul(z,(z[0],-z[1]))==(1,0)
        assert power(z,N+1)==(1,0)
        for q in sorted(todo):
            a,b=power(z,(N+1)//q)
            if gcd(gcd(a-1,b),N)==1:
                witnesses.append((q,t))
                todo.remove(q)
        if not todo:break
    assert not todo
    print('550 last prime, witness t in prime order',qs[-1],[t for q,t in sorted(witnesses)])
hits=[]
for i in range(2,151):
    N=prod(primes[:i])-1
    if pow(2,N-1,N)!=1:continue
    test(N,primes[:i])
    hits.append(i)
print('550 prime indices through 150',hits)
