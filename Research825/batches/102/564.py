"""ID 564. Generate exact rational Bernoulli values via tan'=1+tan^2."""
from math import comb, isqrt, prod
from fractions import Fraction

T=[0,1]
B={2:Fraction(1,6)}
for n in range(2,501):
    row=2*n-2
    c=row
    t=0
    for j in range(1,n):
        t+=c*T[j]*T[n-j]
        c=c*(row-2*j+1)*(row-2*j)//((2*j)*(2*j+1))
    T.append(t)
    B[2*n]=Fraction((-1)**(n+1)*2*n*t,4**n*(4**n-1))
assert B[12]==Fraction(-691,2730)
# Bernoulli recurrence with B1=-1/2
for k in range(2,122,2):
    assert 1-Fraction(k+1,2)+sum(comb(k+1,j)*B[j] for j in range(2,k+1,2))==0

ps=[p for p in range(3,1001,2) if all(p%d for d in range(2,isqrt(p)+1))]
pairs={p:[k for k in range(2,p-2,2) if B[k].numerator%p==0] for p in ps}
assert pairs[37]==[32] and pairs[157]==[62,110]
for k,b in B.items():
    den=2*prod(p for p in ps if k%(p-1)==0)
    assert b.denominator==den
for X in [125,250,500,1000]:
    # The integer cut uses bit length, not an approximation presented as exact log.
    Y=isqrt(8*X//X.bit_length())
    block=[p for p in ps if X//2<p<=X]
    early=[p for p in block if any(k<=Y for k in pairs[p])]
    late=[p for p in block if pairs[p] and min(pairs[p])>Y]
    A=prod(abs(B[k].numerator) for k in B if k<=Y)
    assert A%prod(early)==0
    print(564,X,Y,len(block),len(early),len(late),len(block)-len(early)-len(late),late[:3])
print(564,'odd primes / regular / pairs',len(ps),sum(not x for x in pairs.values()),sum(map(len,pairs.values())))
