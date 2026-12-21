import sys
sys.dont_write_bytecode=True
from arithmetic import *
from math import comb
# Central binomial test, with second-order harmonic check
for p in list(primes(1200))[1:]+[3511]:
    m=p//2
    M=p*p
    S=T=0
    for i in range(1,m+1):
        u=pow(i,-1,M)
        T,S=(T+S*u)%p,(S+u)%M
    C=(-1)**m*comb(p-1,m)
    assert (C-1+p*S-M*T)%(M*p)==0
    assert (S+2*Q(2,p))%p==0
    assert (C%M==1)==(Q(2,p)==0)
    if C%M==1:
        v=(pow(2,p-1,M*p)-1)//M
        print(660,p,'second digit',v,'binomial digit',((C-1)//M)%p)
        assert v and ((C-1)//M-2*v)%p==0
