"""Small divisors, exact Fermat rejections and Lucas trace certificates."""
from math import gcd,isqrt,prod
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def trace_zero(N,n,P):
    z=(P**3-3*P)%N
    for _ in range(n-2):z=(z*z-2)%N
    return z==0
P=prod(p for p in range(3,5000,2) if prime(p))
found=[];small=fermat=0
for n in range(2049):
    N=(3<<n)-1
    if n<=12:
        if prime(N):found.append(n)
        else:small+=1
    elif gcd(P,N)>1:small+=1
    elif pow(2,N-1,N)!=1:fermat+=1
    else:
        z=next(u for u in range(3,256) if trace_zero(N,n,u))
        assert gcd(z*z-4,N)==1 and (2**n-1)**2>N
        found.append(n)
assert len(found)+small+fermat==2049
print(624,'prime indices',found,'small exclusions',small,'Fermat exclusions',fermat)
