"""ID 484. Exact wheel bounds for a single residue class. No floating point."""
from math import gcd, prod, isqrt

cases=(3,5,7,11,13,17,19)
wheels={}
for m in cases:
    L=4*m
    r=1
    for p in (3,5,7,11,13,17,19,23):
        if L%p and L*p<=1500000:
            L*=p
            r*=p-1
    wheels[m]=L,r
B=2*max(L for L,r in wheels.values())
sieve=bytearray([1])*(B+1)
sieve[:2]=bytes(2)
for p in range(2,isqrt(B)+1):
    if sieve[p]:
        sieve[p*p::p]=bytes((B-p*p)//p+1)
for m,(L,r) in wheels.items():
    M=4*m
    assert r==sum(gcd(a,L)==1 for a in range(M-1,L,M))
    primes=[a for a in range(M-1,2*L,M) if sieve[a]]
    h=len(primes)
    R_num=prod(primes)
    R_den=prod(a-1 for a in primes)
    c=10**5
    R=(c*R_num+R_den-1)//R_den
    assert R<m*c
    d=L//r
    bound=h+r*((m*c)**d-R**d)//R**d+1
    assert (r+bound-1-h)*R**d <= r*(m*c)**d < (r+bound-h)*R**d
    print('484 m,L,r,h,upper*1e5,d,min k',m,L,r,h,R,d,bound)

# Independent check of the target over all composites up to 100,000.
N=100000
phi=list(range(N+1))
for p in range(2,N+1):
    if phi[p]==p:
        for i in range(p,N+1,p):
            phi[i]-=phi[i]//p
assert all(phi[n]==sum(gcd(n,j)==1 for j in range(1,n+1)) for n in range(1,501))
assert all((n-1)%phi[n] for n in range(2,N+1) if not sieve[n])
print('484 composites tested',N-1-sum(sieve[:N+1]))
