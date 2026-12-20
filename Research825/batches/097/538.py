"""Partial-factor primality certificates with a two-residue cofactor test."""
from math import gcd,isqrt,lcm

def primes(N):
    s=bytearray([1])*(N+1)
    for i in range(2,N+1):
        if s[i]:
            yield i
            s[i*i::i]=bytes(len(range(i*i,N+1,i)))

def bounds(p,F):
    # least integer >1 in each of two admissible classes
    m=lcm(8*p,F)
    lo=[1+m]
    for k in range(1,8*p+1):
        d=1+k*F
        if d%8==5 and (d+1)%p==0:
            lo.append(d)
            break
    return lo

def certify(p,N):
    assert N%8 in (1,5) and N%p==(1 if N%8==1 else p-1)
    def enough(F):
        v=bounds(p,F)
        if N%8==1:return min(v)**2>N
        return len(v)==2 and v[0]*v[1]>N
    F=1
    cert=[]
    if not enough(F):
        for r in [*primes(240000),665857]:
            if r>240000:assert all(r%i for i in range(2,isqrt(r)+1))
            if (N-1)%r:continue
            base=next(a for a in range(2,100)
                      if pow(a,N-1,N)==1 and gcd(pow(a,(N-1)//r,N)-1,N)==1)
            cert.append((r,base))
            while (N-1)%(F*r)==0:
                F*=r
            if enough(F):break
    assert enough(F),p
    for r,a in reversed(cert[:]):
        v=F
        while v%r==0:v//=r
        if enough(v):
            F=v
            cert.remove((r,a))
    assert enough(F)
    print("538 prime index, F, witnesses",p,F,cert)
    return F*F<N

P=[0,1]
while len(P)<=500:P.append(2*P[-1]+P[-2])
hits=[2]
short=[]
rejected=0
for p in primes(500):
    if p==2:continue
    N=P[p]
    witness=next((a for a in range(2,min(N,100)) if pow(a,N-1,N)!=1),None)
    if witness:
        rejected+=1
        continue
    if certify(p,N):short.append(p)
    hits.append(p)
print("538 hits",hits,"rejected",rejected,"small F",short)
assert hits==[2,3,5,11,13,29,41,53,59,89,97,101,167,181,191]
assert rejected==80 and short==hits[1:]
