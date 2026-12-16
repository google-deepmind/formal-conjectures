"""ID 243. Exact reciprocal pruning. Composite cofactors cannot be accepted."""
from math import isqrt,prod
def prime(n):
    return n>=2 and (n==2 or n%2==1 and all(n%d for d in range(3,isqrt(n)+1,2)))
primes=[x for x in range(3,100000,2) if prime(x)]
nodes=[0]*11
top=[0]*11
fits=0
def search(P,D,k,start):
    global fits
    nodes[k]+=1
    if k==1:
        if (P-1)%D: return
        y=(P-1)//D
        if y>=primes[start]:
            fits+=1
            assert not prime(y)
        return
    while True:
        q=primes[start]
        top[k]=max(top[k],q)
        if q*D>=k*P:break
        # Maximal remaining reciprocals.
        assert start+k<=len(primes)
        a,b=P,D
        for p in primes[start:start+k]:
            a,b=a*p,b*p-a
        if b>=0:break
        if q*D>P:
            search(P*q,D*q-P,k-1,start+1)
        start+=1
search(1,1,10,0)
print('243 nodes by terms left, largest tested primes, integral ordered last slots',nodes,top,fits)

# A concrete false positive for the relaxed tests with M=120.
from itertools import count
from fractions import Fraction
assert sum(Fraction(1,q) for q in primes[:17])<2
def leg(a,p):
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def pool():
    for k in count(3):
        q=120*k+1
        if prime(q):
            yield q
stream=pool()
base=[239,17]+[next(stream) for i in range(14)]
P=prod(base)
def mask(values):
    return sum((s<0)<<i for i,s in enumerate(values))
need=mask(leg(P//q,q) for q in base)
seen={}
for i in range(10000):
    r=next(stream)
    tag=mask(leg(r,p) for p in base)
    q=seen.get(need ^ tag)
    if q and leg(P*r,q)==1:
        witness=base+[q,r]
        break
    seen[tag]=r
else:
    raise AssertionError('no pair')
N=prod(witness)
error=sum(N//q for q in witness)-1-N
assert len(set(witness))==18 and all(prime(q) for q in witness)
assert all(leg(N//q,q)==1 for q in witness) and error%120==0 and error!=0
print('243 relaxed test only, modulus 120',witness)
