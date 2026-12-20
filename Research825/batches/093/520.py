"""Finite exact covering obstruction for base 17 F19*, using only integers."""
from math import gcd,isqrt
from fractions import Fraction as F
from collections import Counter

D=3000
L=25740

def primes_of(d):
    w=d
    for i in range(2,isqrt(d)+1):
        if w%i==0:
            while w%i==0:w//=i
            yield i
    if w>1:yield w

def classes(bound):
    powers=[1]
    a=b=1
    for d in range(1,bound+1):
        powers.append(powers[-1]*289)
        a*=69785
        b*=9
        n=gcd(powers[d]-1,a-b)
        n//=n&-n
        for ell in primes_of(d):
            q=gcd(n,powers[d//ell]-1)
            while q>1:
                n//=q
                q=gcd(n,q)
        if n>1:
            t=69785%n
            for j in range(d):
                if gcd(t-9,n)>1:yield d,j
                t=t*289%n
R=list(classes(D))
assert len(R)==len(set(R))
S=set(range(L))
for d,j in R:
    if L%d==0:S.difference_update(range(j,L,d))

# Group identical projections before applying the union bound.
keep=F(len(S),L)
for g in {gcd(d,L) for d,j in R}:
    count=Counter(x%g for x in S)
    for d,j in R:
        if gcd(d,L)==g: keep-=F(count[j%g]*g,L*d)
assert keep>0
print('520 classes',len(R),'core survivors',len(S),'per',L)
print('520 lower density in millionths',int(keep*10**6))
print('520 additional classes needed',-(-(keep*(D+1))//1))

# Replay sublists directly on small examples in little-endian order.
for k in range(13):
    N=(4105*17**k-9)//16
    digits=[9]*k+[1,15]
    def val(ds):return sum(x*17**i for i,x in enumerate(ds))
    assert val(digits)==N
    actual={val([x for i,x in enumerate(digits) if mask>>i&1])
            for mask in range(1<<len(digits))}
    assert actual=={val([9]*i+suffix) for i in range(k+1)
                    for suffix in ([],[1],[15],[1,15])}
    assert (N%2)==k%2
    if k>0 and k%2==0:
        t=5*17**(k//2)
        assert (t-3)%2==(t+3)%8==0
        assert val([9]*k+[1])==((t-3)//2)*((t+3)//8)
print('520 sublists checked through k=12')

# A stronger lower bound. After fixing the core residue each
# residual prime power is independent of every other base prime.
parts=[]
moduli={}
for d,j in R:
    g=gcd(d,L)
    m=d//g
    if m==1:continue
    primes=list(primes_of(m))
    q=primes[0] if len(primes)==1 else 0
    if q:moduli[q]=max(moduli.get(q,1),m)
    parts.append((d,j,g,m,q,pow(L//g,-1,m)))
total=0
capacities=[]
for s in sorted(S):
    forbidden={}
    rest=F(0)
    for d,j,g,m,q,inv in parts:
        if (j-s)%g:continue
        if not q:
            rest+=F(1,m)
            continue
        r=((j-s)//g*inv)%m
        forbidden.setdefault(q,set()).update(range(r,moduli[q],m))
    good=F(1)
    for q,U in forbidden.items():good*=F(moduli[q]-len(U),moduli[q])
    capacities.append(max(F(0),good-rest))
    total+=capacities[-1]
lower=total/L
assert lower>=keep
cost=F(0)
for g in range(1,L+1):
    if L%g:continue
    d=(D//g+1)*g
    while gcd(d,L)!=g:d+=g
    max_count=max(Counter(x%g for x in S).values())
    cost=max(cost,F(max_count*g,L*d))
print('520 refined lower millionths',int(lower*10**6),'max cost',cost,'extra classes',-(-(lower/cost)//1))
assert lower>F(44127,10**6) and cost==F(2,7293) and lower>160*cost

# Dual certificate. The search used linear programming, the check is rational.
from pathlib import Path
w=list(map(int,Path(__file__).with_name("weights520.txt").read_text().split()))
assert len(w)==len(S) and min(w)>=0
peak=F(0)
for g in range(1,L+1):
    if L%g:continue
    m=D//g+1
    while gcd(m,L//g)!=1:m+=1
    mass=Counter()
    for x,z in zip(sorted(S),w):mass[x%g]+=z
    peak=max(peak,F(max(mass.values()),m))
ratio=sum(a*b for a,b in zip(w,capacities))/peak
print("520 dual ratio lower millionths",int(ratio*10**6),"necessary primes",-(-ratio//1))
assert ratio>175
