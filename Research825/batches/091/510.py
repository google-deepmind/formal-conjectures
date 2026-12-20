"""ID 510. Integer sieve and rational enclosures for first-gap products."""
from fractions import Fraction as F
from math import isqrt,prod

def sieve(n):
    s=bytearray([1])*(n+1)
    s[:2]=bytes(2)
    for i in range(2,isqrt(n)+1):
        if s[i]:s[i*i::i]=bytes((n-i*i)//i+1)
    return (i for i in range(n+1) if s[i])

def atanh2(t):
    # Enclose log((1+t)/(1-t)) by 12 terms and geometric tail.
    assert 0<=t<=F(1,3)
    v=2*sum(t**i/i for i in range(1,24,2))
    return v,v+2*t**25/(25*(1-t*t))
def log_interval(n):
    k=n.bit_length()-1
    a,b=atanh2(F(1,3))
    c,d=atanh2(F(n-2**k,n+2**k))
    return k*a+c,k*b+d

B=10**7
it=sieve(B)
p=next(it)
T=[1]
records=[]
for q in it:
    g=q-p
    if g>=len(T):
        records.append((p,g))
        assert sum(t<p for t in T[1:])==len(T)-1
        T.extend([p]*(g+1-len(T)))
        assert sum(t<p+1 for t in T[1:])==g
    p=q
assert records[-1]==(4652353,154)
for h in range(1,len(T)):
    assert T[h]==min(p for p,g in records if g>=h)
print('510 completed gaps through',B,'records',len(records),'last',records[-1])
for H in [25,64,100,144]:
    lo,hi=log_interval(prod(T[1:H+1]))
    a=lo*3/(2*H*isqrt(H))
    b=hi*3/(2*H*isqrt(H))
    lower=int(a*10**6)
    assert lower<=a*10**6<=b*10**6<lower+1
    print('510 H',H,'scaled normalized log product in',lower,lower+1,'units of 1e-6')
