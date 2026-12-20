from math import gcd,isqrt,prod
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
B=10
ps=[p for p in range(B+1,60) if prime(p)][:B]
q,M=1,2
for b,p in enumerate(ps,1):
    q+=M*((2*b*b-q)*pow(M,-1,p)%p)
    M*=p
assert M==2*prod(ps) and gcd(q,M)==1 and 0<q<M
assert all(q-2*b*b>p and (q-2*b*b)%p==0 for b,p in enumerate(ps,1))
print(616,ps,q,M)
