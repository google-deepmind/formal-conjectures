"""Check the conic count, two-sum image and prime-power lifting."""
from math import isqrt
def T(n):return n*(n+1)*(n+2)//6
for p in range(5,500):
    if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
    A={T(n)%p for n in range(p)}
    chi=1 if p%3==1 else -1
    assert len(A)*3==2*p+chi
    assert A=={T(n)%p for n in range(p) if (3*(n+1)**2-1)%p}
    assert min(len(A & {(t-v)%p for v in A}) for t in range(p)) >= (p+2*chi)//3
    assert len({(a+b)%p for a in A for b in A})==p
    assert sum((x*x+x*y+y*y-1)%p==0 for x in range(p) for y in range(p))==p-(1 if p%3==1 else -1)
for p,k in [(2,15),(3,10),(5,6),(7,5),(11,4),(13,4)]:
    q=p**k
    step=2 if p==2 else 3 if p==3 else p
    period=q*step if p<5 else q
    A={T(n)%q for n in range(period)}
    if p<5: assert len(A)==q
    else:
        z={T(p*n)%q for n in range(q//p)}
        assert len(z)==q//p and all(v%p==0 for v in z)
    print("544 modulus, distinct values",q,len(A))
# Independent pair sums and complements at the claimed maximum.
N=343867
S=[]
while T(len(S))<=N:S.append(T(len(S)))
P={x+y for x in S for y in S if x+y<=N}
assert P.isdisjoint({N-u for u in P})
print("544 maximum obstruction candidate",N,len(S),len(P))
