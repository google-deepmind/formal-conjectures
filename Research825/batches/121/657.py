import sys
sys.dont_write_bytecode=True
from arithmetic import *
w=[];m=[];n=0
for p in primes(5000000):
    if p<=3:continue
    n+=1
    if not Q(2,p):w.append(p)
    if not Q(3,p):m.append(p)
assert w==[1093,3511] and m==[11,1006003] and set(w).isdisjoint(m)
print(657,n,'primes above 3 through five million',w,m)
for p in [*w,*m]:print(p,Q(2,p),Q(3,p))
# All nontrivial roots must be stationary. Verify orbit propagation.
for p in primes(1000):
    if p<5:continue
    R={x for x in range(1,p-1) if F(x,p)==0}
    assert all(orbit(x,p)<=R for x in R)
    assert (1 in R and 2 in R)==(Q(2,p)==Q(3,p)==0)
    assert 2*len(R)+2<=p-1
for p in primes(10000):
    if p<=73:continue
    S=set().union(*(orbit(i,p) for i in [1,2,3,8]))
    assert len(S)==21
    assert all((x*x+x+1)%p for x in S)
print('four separated orbits above 73 through 10000')
# Count roots and compare the adjacent-base sieve with exact CRT.
from fractions import Fraction
survive=Fraction(1)
X=1000000
excluded=bytearray(X+1)
for p in list(primes(1000))[1:]:
    M=p*p
    lifts=[pow(r,p,M) for r in range(1,p-1) if not F(r,p)]
    if p<=43:
        assert sorted(lifts)==[a for a in range(M) if pow(a,p-1,M)==pow(a+1,p-1,M)==1]
    survive*=1-Fraction(len(lifts),M)
    for v in lifts:
        excluded[v::M]=bytes([1])*len(excluded[v::M])
print('no adjacent hit for p<=1000, per million under CRT, actual prefix',int(X*survive),X-sum(excluded))
S=set()
for a in [1,2,3,8]:
    for t in (a,-1-a):S.update([Fraction(t),Fraction(1,t),-1-Fraction(1,t)])
D={abs(x.numerator*y.denominator-x.denominator*y.numerator) for x in S for y in S if x!=y}
assert len(S)==21 and 0 not in D and {d for d in D if d>73}=={80}
print('orbit determinants',sorted(D))
