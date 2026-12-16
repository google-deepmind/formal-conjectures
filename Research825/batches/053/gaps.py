"""ID 319. Deterministic two-prime shell certificates via factored offsets."""
from hashlib import sha256
from math import gcd,isqrt,prod

N=70500000000000
length=8192
radius=2048
high=N+length+1+radius
# Segment the larger factor of p-1. Retain all distinct prime divisors.
small=bytearray([1])*(isqrt(high)+1)
small[:2]=bytes(2)
remaining=list(range(N,high+1))
factors=[[] for _ in remaining]
for q in range(2,len(small)):
    if not small[q]:
        continue
    if q*q<len(small):
        small[q*q::q]=bytes((len(small)-1-q*q)//q+1)
    for i in range(-N%q,len(remaining),q):
        factors[i].append(q)
        while remaining[i]%q==0:
            remaining[i]//=q
for v,f in zip(remaining,factors):
    if v>1:
        f.append(v)
wheel=prod(i for i in range(2,101) if small[i])

def prove(p,F):
    assert F*F>p and (p-1)%F==0
    if gcd(p,wheel)!=1 or pow(2,p-1,p)!=1:
        return None
    witnesses=[]
    for q in factors[F-N]:
        for a in range(2,40):
            if (a==2 or pow(a,p-1,p)==1) and gcd(pow(a,(p-1)//q,p)-1,p)==1:
                witnesses.append((q,a))
                break
        else:
            return None
    return witnesses

def prime(m,left):
    # left has m^2 < p < m(m+1), right m(m+1) < p < (m+1)^2.
    for a in range(2,radius):
        F=m+a if left else m+1+a
        p=F*(m+1-a)+1
        if not p%2:
            continue
        cert=prove(p,F)
        if cert:
            assert m*m<p<m*(m+1) if left else m*(m+1)<p<(m+1)**2
            return a,p,cert
    raise AssertionError((m,left))

digest=sha256()
maxima=[0,0]
for m in range(N+1,N+length+1):
    for i in range(2):
        a,p,cert=prime(m,i==0)
        maxima[i]=max(maxima[i],a)
        digest.update((str((m,i,a,p,cert))+'\n').encode())
print("319 shell range, certified primes",N+1,N+length,2*length)
print("319 maximum offsets, witness SHA256",maxima,digest.hexdigest())
