"""Wilson reflection and proper factors, using only exact integers."""
from math import factorial,isqrt
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
short={(n,s):factorial(n)+s for n in range(14) for s in (-1,1) if prime(factorial(n)+s)}
print("prime values through n=13",sorted(set(short.values())))
B=10000
Q=20000
covered=set()
primes=[q for q in range(3,Q+1,2) if prime(q)]
for q in primes:
    r=1
    for d in range(1,q):
        n=q-d
        if n<4:break
        if n<=B and r in (1,q-1):
            s=(-1)**(d+1)*(1 if r==1 else -1)
            if n<=8 and factorial(n)+s<=q:continue
            if d>=3:assert factorial(min(d-1,10))+1>=q
            covered.add((n,s,q))
        r=r*d%q
# Check all recorded witnesses and completeness independently using prefix residues.
forward=set()
for q in primes:
    r=1
    for n in range(1,min(B+1,q)):
        r=r*n%q
        if n>=4 and r in (1,q-1):
            s=1 if r==q-1 else -1
            if n>=9 or factorial(n)+s>q:forward.add((n,s,q))
assert covered==forward
hits={s:{n for n,t,q in covered if t==s} for s in (-1,1)}
print('factor witnesses, minus, plus, both',len(covered),len(hits[-1]),len(hits[1]),len(hits[-1]&hits[1]))
for n in range(4,B+1):
    if prime(n+1):assert (n,1,n+1) in covered
    if prime(n+2):assert (n,-1,n+2) in covered
print('first ten simultaneous exclusions',sorted(hits[1]&hits[-1])[:10])
