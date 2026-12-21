import sys
sys.dont_write_bytecode=True
from lucas import *
from itertools import product
def lift(a,p):
    return V(a,p,p*p)
cnt=0
for p in primes(73)[1:]:
    for a in range(p):
        if not symbol(a,p):continue
        pos=lift(a,p)
        assert pos%p==a
        hits=[]
        for t in range(a,p*p,p):
            assert lift(t,p)==pos
            if passes(t,p):hits.append(t)
            cnt+=1
        assert hits==[pos]
print(654,cnt,'unramified local lifts')
P=(3,5,7)
def squarefree(d):
    return all(d%(q*q) for q in range(2,isqrt(d)+1))
def example(profile):
    a,M=1,2
    for p,(s,b) in zip(P,profile):
        r=next(i for i in range(p) if symbol(i,p)==s)
        v=lift(r,p)+(0 if b else p)
        a+=M*((v-a)*pow(M,-1,p*p)%(p*p))
        M*=p*p
    for t in range(a,a+100*M,M):
        if squarefree(t*t+4):
            assert tuple((symbol(t,p),passes(t,p)) for p in P)==profile
            return t
    raise AssertionError
examples=[example(prof) for prof in product(list(product((-1,1),(False,True))),repeat=3)]
assert len(set(examples))==64
print(654,'all 64 profiles at 3,5,7. Max trace',max(examples),'traces',examples)
