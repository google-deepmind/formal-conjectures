"""ID 274. Test modular arithmetic on the Lambert coefficients. No analytic inference."""
from math import gcd,isqrt
from density import partitions, pent, conv
N=1<<19
p=partitions(N)
assert conv(p,pent(N),N)==1
def transform(data,D):
    b=[0]*len(data)
    for m in range(1,len(data)):
        if data[m]:
            for n in range(1,(len(data)-1)//m+1):
                if gcd(n,D)==1:
                    b[n*m]^=1
    return b
def hecke(b,l):
    return [b[n*l]^(b[n//l] if n%l==0 else 0) for n in range(1,(len(b)-1)//l+1)]
def periodic(m):
    return int(m%6==1)
for D in (23,47,71,95,119,143,167,191):
    assert D%24==23 and all(D%(j*j) for j in range(2,isqrt(D)+1))
    L=isqrt((24*(N-1)-1)//D)
    A=[(p>>((D*i*i+1)//24))&1 if gcd(i,6)==1 else 0 for i in range(L+1)]
    even_odd=[tuple(A[i] for i in range(t,L+1,6)) for t in (1,5)]
    assert all(set(w)=={0,1} for w in even_odd)
    failures=[]
    for T in range(6,121,6):
        w=next(i for i in range(1,L-T+1) if A[i]!=A[i+T])
        failures.append(w)
    b=transform(A,D)
    C=[periodic(m) for m in range(L+1)]
    fake=C[:]
    fake[5]^=1
    for l in [7,13,19]:
        if D%l==0:continue
        assert not any(hecke(transform(C,D),l))
        assert hecke(transform(fake,D),l)[4]==1
        # The Hecke formula on actual b, independently via the l-free part.
        for n,t in enumerate(hecke(b,l),1):
            u,v=n,l
            while u%l==0:
                u//=l
                v*=l
            # The two top powers in b(ln) remain after cancellation.
            val=0
            for d in range(1,u+1):
                if u%d==0 and gcd(u//d,D)==1:
                    val ^= A[d*v]^A[d*(v//l)]
            assert t==val
    print('274 D, largest m, first changed indices for T=6,...,120',D,L,failures)
