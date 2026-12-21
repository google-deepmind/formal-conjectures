import sys
sys.dont_write_bytecode=True
from lucas import *
# Binomial expansion through second order in p.
for p in primes(3000)[1:]:
    m=p**3
    h=0
    five=1
    t=0
    for k in range(1,p):
        u=pow(k,-1,p*p)
        if k%2==0:
            five=five*5%m
            t=(t-p*five*u*(1-p*h))%m
        h=(h+u)%p
    delta=(t-(pow(2,p-1,m)-1))%m
    assert delta==pow(2,p-1,m)*(V(1,p,m)-1)%m
    assert delta%p==0 and delta%(p*p)!=0
print(653,'second-order identities',len(primes(3000))-1)
