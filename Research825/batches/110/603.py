from sympy import isprime
def s(n):return sum(map(int,str(n)))
C=D=0
for u in range(1,100001):
    if s(6720*u)-s(140*u)!=10 or s(6720*u)-s(1344*u)!=3:continue
    C+=1
    for k in range(4,12):
        T=u*10**k
        p,q=140*T+23,1344*T+221
        assert q<2**64
        if not (isprime(p) and isprime(q)):continue
        n=48*p
        assert n+1==5*q and s(n)==11+s(p) and s(n+1)==5+s(q)
        if u%10:
            D+=1
            if D<=6:print(603,u,k,n,p,q)
print(603,C,D)
# Nonoverlapping neutral blocks. Finite local obstruction test includes
# both prime values of the initial seed, which require different residues.
from math import gcd
from sympy import primerange
for mask in range(1<<12):
    u=1+9999*sum(10**(8*i) for i in range(1,13) if mask>>(i-1)&1)
    assert all(s(a*u)==s(a)+36*mask.bit_count() for a in (6720,140,1344))
P=list(primerange(2,10000))+[1400023,13440221]
res={}
for ell in P:
    good=[t for t in range(3) if gcd(ell,(140*10000*(1+9999*t)+23)*(1344*10000*(1+9999*t)+221))==1]
    assert good
    res[ell]=good[0]
print(603,'neutral masks',4096,'primes',len(P),'nonzero choices',[(l,t) for l,t in res.items() if t])
# Check the square-root construction with a fixed sieve (all primes <= 19).
H=3*7*11*13*17*19
for d in range(10,31):
    for v in {H, (10**d//(6720*H))*H}:
        u=1+10**4*v*(10**d-1)
        assert all(s(a*u)==s(a)+9*d for a in (6720,140,1344))
        T=u*10000
        assert gcd((140*T+23)*(1344*T+221),10*H)==1
print(603,'square-root window tests passed')
