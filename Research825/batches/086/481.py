"""ID 481. Clip the gaps of the primes and of a deliberately thinned subset."""
from math import isqrt
from fractions import Fraction as Q

def floor046(N):
    h=1
    while (h+1)**50<=N**23:
        h+=1
    return h

def clip(s,N):
    C=0
    reciprocal=Q(0)
    counts=[]
    a=N*N
    for n in range(N,2*N):
        end=(n+1)**2
        k=0
        local=0
        while True:
            p=s.find(b'\x01',a+1,end)
            z=end if p<0 else p
            local+=(z-a)**2
            a=z
            if z==end: break
            k+=1
        assert local*(k+1)>=(2*n+1)**2
        reciprocal+=Q((2*n+1)**2,k+1)
        C+=local
        counts.append(k)
    assert reciprocal<=C
    return C,counts

def gaps(s,N):
    a=s.rfind(b'\x01',0,N*N)
    assert a>=2
    total=0
    while a<(2*N)**2:
        b=s.find(b'\x01',a+1)
        assert b>a
        total+=(b-a)**2
        a=b
    return total

H=4096
end=4*H**2+10000
s=bytearray(b'\x01')*end
s[:2]=bytes(2)
for p in range(2,isqrt(end-1)+1):
    if s[p]:
        s[p*p::p]=bytes((end-1-p*p)//p+1)

for j in range(4,13):
    N=2**j
    q= floor046(N)
    g=gaps(s,N)
    c,counts=clip(s,N)
    assert c<=g and min(counts)>0
    erased=[n for n in range(N+1,2*N-1,3)
            if min(counts[n-N-1:n-N+2])>0][:q]
    assert len(erased)==q
    cost=0
    for n in erased:
        a,b=n*n,(n+1)**2
        cost+=(b-a)**2
        s[a+1:b]=bytes(b-a-1)
    g1=gaps(s,N)
    c1,counts1=clip(s,N)
    assert counts1.count(0)==q
    assert c1<=g1<=3*(g+cost)
    print("481 N, min primes, erased, original/modified square costs",N,min(counts),q,g,g1)
