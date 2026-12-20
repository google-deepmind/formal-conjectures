"""Thabit triple exclusion and finite-prime avoidance."""
from math import gcd,isqrt,prod,lcm
from collections import Counter
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def triple(n):return (3<<(n-1))-1,(3<<n)-1,(9<<(2*n-1))-1
assert [n for n in range(2,16) if all(map(prime,triple(n)))]==[2,4,7]
ps=[p for p in range(3,40000,2) if prime(p)]
M=prod(ps)
reasons=Counter();fallback=[]
for n in range(16,8193):
    p,q,r=triple(n)
    assert p>40000 and gcd(p,q)==gcd(p,r)==gcd(q,r)==1
    for i,z in enumerate((p,q,r)):
        if gcd(z,M)>1:
            reasons[i]+=1
            break
    else:
        if pow(2,p,q)==1:
            fallback.append(n)
            assert pow(2,p-1,p)!=1
        reasons[3]+=1
assert fallback==[391,4204] and [reasons[i] for i in range(4)]==[6732,1246,160,39]
print(625,'Fermat fallback',fallback,'exclusion counts',list(map(reasons.get,range(4))))
L=lcm(*(p-1 for p in ps))
n=L-1
for p in ps:
    assert (n+1)%(p-1)==0
    assert all(t%p for t in (3*pow(2,(n-1)%(p-1),p)-1,3*pow(2,n%(p-1),p)-1,9*pow(2,(2*n-1)%(p-1),p)-1))
print(625,len(ps),'odd primes avoided at n of bit length',n.bit_length())
# Preserve exact valuations starting with n=11, avoiding 2,3,5,7,13.
start=11
old=triple(start)
assert all(gcd(v,2*3*5*7*13)==1 for v in old)
# A common exponent via a multiple of all group orders would be huge.
# Instead take the product of p^e*(p-1), p^e exactly dividing one old value.
moduli=[]
for v in old:
    d=3
    while d*d<=v:
        if v%d==0:
            power=1
            while v%d==0:
                v//=d
                power*=d
            moduli.append((d,power))
        d+=2
    if v!=1:moduli.append((v,v))
step=lcm(12,*(power*(p-1) for p,power in moduli))
j=start+step
for p,power in moduli:
    m=p*power
    assert pow(2,j,m)==pow(2,start,m) and step%12==0
print(625,'first preservation step',step,'prime powers',len(moduli))
