"""Exact abundancy and divisibility. Lucas-Lehmer for the Mersenne primes."""
from fractions import Fraction as F
from math import isqrt,prod
def trial(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
composite={11:[23,89],23:[47,178481],29:[233,1103,2089],
           37:[223,616318177],41:[13367,164511353],
           43:[431,9719,2099863],47:[2351,4513,13264529],
           53:[6361,69431,20394401],59:[179951,3203431780337]}
hits=[2]
assert sum(d for d in range(1,7) if 6%d==0)==12
for p in range(3,62,2):
    if not trial(p):
        continue
    M=2**p-1
    N=2**(p-1)*M
    s=4
    for _ in range(p-2):
        s=(s*s-2)%M
    if p in composite:
        Q=composite[p]
        assert s and prod(Q)==M and len(set(Q))==len(Q) and all(map(trial,Q))
        assert all(q%(2*p)==1 for q in Q)
        sigma=prod(q+1 for q in Q)
    else:
        assert s==0
        sigma=M+1
    H=sum(F(1,j) for j in range(1,p+1))
    k=p-((p//H).bit_length()-1)
    assert 0<=sigma-2**p<M*H/p<2**k
    total=M*sigma
    assert (total%(2**k)==0)==(total==2*N)==(s==0)
    if total==2*N:
        hits.append(p)
    print("540 p,k,v2(sigma(N))",p,k,(total&-total).bit_length()-1)
print("540 even perfect exponents through 61",hits)
