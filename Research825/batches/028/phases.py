"""Gram and tensor moments, least exceptional counts, exact quadratic-field tests."""
from math import isqrt, gcd
from fractions import Fraction as F


for d in (69,70,71,72,75):
    N = d*d
    A2 = (d-2)**2*(d+1)
    assert A2>4
    # (sum z^k)^2 for k=1,2 from the scaled frame constants
    assert (F(2*d,d+1)-2)*(d+1)==-2
    B = next(b for b in range(N-1) if 9*b>=16 and (9*b-16)**2>=64*A2)
    assert (9*(B-1)-16)**2<64*A2
    T=(N*(N-1)*B+5)//6
    f=max(i for i in range(1,d+2) if (d+1)%(i*i)==0)
    q=(d+1)//(f*f)
    D=q if q%4==1 else 4*q
    # Forbid odd m, and m=2*p^a for every prime p dividing d+1.
    for p in range(2,d+2):
        if (d+1)%p==0 and all(p%j for j in range(2,isqrt(p)+1)):
            assert (N-2)%p != (-2)%p
    def allowed(m):
        if m%2 or m%D:
            return False
        return not any((d+1)%p==0 and all(p%j for j in range(2,isqrt(p)+1))
                       and p**a==m//2 for p in range(2,d+2) for a in range(1,m.bit_length()+1))
    first=next(m for m in range(1,1001) if allowed(m))
    print(d,N,A2,B,T,D,first)
