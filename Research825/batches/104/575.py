"""ID 575. Exact multiplicity and square-count tests on reduced progressions."""
from collections import Counter
from math import gcd,isqrt

def multiplicity(q):
    m=q
    e=0
    while m%2==0:
        m//=2
        e+=1
    r=[1,1,2,4][min(e,3)]
    p=3
    while p*p<=m:
        if m%p==0:
            r*=2
            while m%p==0:
                m//=p
        p+=2
    return r*(2 if m>1 else 1)

maxima=[]
ncase=0
for q in range(1,1001):
    r=multiplicity(q)
    roots=Counter(x*x%q for x in range(q) if gcd(q,x)==1)
    assert set(roots.values())=={r}
    assert r*r*3<=8*q
    if 3*r*r==8*q:
        maxima.append(q)
    elif 15*r*r==32*q:
        assert q==120
    else:
        assert 15*r*r<32*q
    for a0 in roots:
        a=a0 or 1
        if (q,a)==(1,1):
            a=2
        N=101
        k=sum(isqrt(q*i+a)**2==q*i+a for i in range(N))
        assert (max(0,k-r))**2*q<=r*r*(N-1)
        ncase+=1
assert maxima==[24]
print('575 moduli 1..1000, reduced square-residue starts at N=101',ncase,'maximal ratio moduli',maxima)
from math import prod
assert 24*500**2-23 > (3*(810+2))**2
assert 32*100**2<15*147**2 and 147*5+8<810
P=1
for k,p in enumerate([3,5,7,11,13,17,19,23,29,31,37,41],1):
    P*=p
    if 3<=k<=7:
        assert 2*4**k*500**2 < (810-2**(k+1))**2*P
    if 8<=k<=11:
        assert (2*256**2*100**2)**k < 51**(2*k)*P**(16-k)
        assert 51*5+512<810
assert 2*4**12*1000**2<P
assert (5*2**13)**4 < 7**4*8*P
print(575,'step <= N^2 or <=11 odd prime divisors, constants checked for N >=250000')
