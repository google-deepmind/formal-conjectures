"""Small direct sieve and independent prime-power product checks for McCranie."""
from math import isqrt

def prime(n):
    return n >= 2 and all(n%i for i in range(2,isqrt(n)+1))

def hit(n,S):
    if not S or (n-1)%S:
        return None
    k=(n-1)//S
    if k<=1 or not k%2:
        return None
    p,q=(3*k+1)//2,3*k+4
    assert prime(p) and prime(q) and p*p*q==n
    return (k,n)

N=500000
proper=[0]*(N+1)
for d in range(2,N//2+1):
    for n in range(2*d,N+1,d):
        proper[n]+=d
small=[v for n in range(2,N+1) if (v:=hit(n,proper[n]))]
print("455 sieve limit and odd-index hits",N,small)
P=[p for p in range(2,401) if prime(p)]
records=[(p,a,p**a,(p**(a+1)-1)//(p-1)) for p in P for a in range(1,13)]
found=[]
count=0
for p,a,x,s in records:
    for q,b,y,t in records:
        if q<=p:continue
        count+=1
        n=x*y
        if n<=N:
            assert s*t-n-1==proper[n]
        if (v:=hit(n,s*t-n-1)):
            assert (a,b)==(2,1) and q==2*p+3
            found.append(v)
print("455 prime pairs with exponents through 12, odd-index hits",count,len(found))
assert sorted(small)==sorted(v for v in found if v[1]<=N)
