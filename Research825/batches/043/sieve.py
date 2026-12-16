"""ID 265. Factorial prefixes by remainder tree and exact Selberg weights."""
from fractions import Fraction
from math import gcd, isqrt, factorial
from collections import Counter

N=65536
bound=100000
def build(a,b):
    # For L,F starting at !a,a!, update L to L+F*S and F to F*T.
    if b==a+1:
        return (a if isp[a] and a>2 else 1,1,a+1,None,None)
    m=(a+b)//2
    l,r=build(a,m),build(m,b)
    return (l[0]*r[0],l[1]+l[2]*r[1],l[2]*r[2],l,r)

def descend(node,L,F):
    P,_,_,l,r=node
    if P==1:return
    L,F=L%P,F%P
    if l is None:
        assert F==0
        residues[P]=L
    else:
        descend(l,L,F)
        if r[0]>1:
            Q=r[0]
            descend(r,L+F*(l[1]%Q),F*(l[2]%Q))

isp=bytearray([1])*(N+1)
isp[0]=isp[1]=0
for i in range(2,isqrt(N)+1):
    if isp[i]:
        for j in range(i*i,N+1,i):isp[j]=0
residues={}
descend(build(0,N+1),0,1)
assert len(residues)==sum(isp)-1 and all(residues.values())
# Check independent residue calculation in the initial interval.
for p,x in residues.items():
    if p>1024:break
    u=1
    for j in reversed(range(1,p)):u=(1+j*u)%p
    assert u==x
survive=bytearray([1])*(2*bound+1)
for p,x in residues.items():
    i=(x*pow(4,-1,p)+bound)%p
    survive[i::p]=bytes((2*bound-i)//p+1)
assert survive[bound]
print("265 primes, candidate shifts, survivors, first nonnegative c",
      len(residues),len(survive),sum(survive),
      [4*k for k in range(bound+1) if survive[bound+k]][:8])
for n in range(3,10):
    P=factorial(n)
    L=sum(factorial(i) for i in range(n))
    A=Counter(gcd(P,L-c) for c in range(P))
    assert all(v==sum(gcd(i,P//d)==1 for i in range(1,P//d+1)) for d,v in A.items())
    print('265 n, distinct final gcds, frequency of two',n,len(A),A[2])
for z in (5,17,53,113):
    mu,phi={},{}
    for d in range(1,z+1,2):
        ps=[p for p in residues if p<=d and d%p==0]
        if all(d%(p*p) for p in ps):
            mu[d]=(-1)**len(ps)
            phi[d]=sum(gcd(i,d)==1 for i in range(1,d+1))
    G=sum(Fraction(1,x) for x in phi.values())
    w={d:d*sum(Fraction(mu[m//d]*mu[m],phi[m]) for m in mu if m%d==0)/G for d in mu}
    assert w[1]==1 and all(abs(x)<=1 for x in w.values())
    assert sum(w[d]*w[e]*gcd(d,e)/(d*e) for d in w for e in w)==1/G
    assert sum(survive)<=len(survive)/G+len(w)**2
    print('265 cutoff, weights, integer upper bound',z,len(w),int(len(survive)/G)+len(w)**2)
