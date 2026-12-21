import sys
sys.dont_write_bytecode=True
from arithmetic import *
def audit(a,p):
    # Consecutive residues r_i are a permutation. Accumulate scaled
    # numerator of sum floor(ai/p)/i and its second elementary symmetric sum.
    M=p*p
    b,c,d=0,0,1
    for i in range(1,p):
        t=a*i//p
        c,b,d=(i*c+t*b)%M,(i*b+t*d)%M,i*d%M
    inv=pow(d,-1,M)
    S,T=b*inv%M,c*inv%M
    q=(pow(a,p-1,p*M)-1)//p
    u=pow(a,-1,M)
    assert (q-u*S+p*(u*u*T-q*u*S))%M==0
    assert q%p==Q(a,p)
    return q
for p in primes(1000):
    if p<5:continue
    q=audit(3,p)
    assert (3*q+2*sum(pow(i,-1,p) for i in range(1,p//3+1)))%p==0
for p in (11,1006003):
    q=audit(3,p)
    assert q%p==0 and q!=0
    print(658,p,'second digit',q//p)
