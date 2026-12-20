"""Singmaster half-column test for large prime-power divisors."""
from math import comb, factorial

def residue(n,k,p,Q):
    # Q = p^a > k divides the binomial coefficient.
    t=comb(n,k)
    assert Q>k and t%Q==0
    m,i=divmod(n,Q)
    assert i<k and m>=1
    D=(-1)**(k-1-i)*k*comb(k-1,i)
    h=1
    while h*p<=k:h*=p
    assert (D*(t//Q)-m)%(Q//h)==0

def half(t,d):
    for k in range(1,d+1):
        # floor((k! t)^(1/k)) via integer Newton and a final certificate.
        y=factorial(k)*t
        x=1<<((y.bit_length()+k-1)//k)
        while True:
            z=((k-1)*x+y//x**(k-1))//k
            if z>=x:break
            x=z
        assert x**k<=y<(x+1)**k
        for n in range(max(x,2*k),x+k):
            if comb(n,k)==t:
                yield n,k

def multiplicity(half_pairs):
    return sum(1 if n==2*k else 2 for n,k in half_pairs)

count=0
for n in range(2,181):
    for k in range(1,n//2+1):
        t=comb(n,k)
        for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43):
            Q=p
            while t%Q==0:
                if Q>k:
                    residue(n,k,p,Q)
                    count+=1
                Q*=p
print(599,'residues',count)
pairs=list(half(3003,12)) # 2^k <= t
assert multiplicity(pairs)==8
print(599,'baseline',pairs)
tests=0
for d in range(3,17):
    for p in (2,3,5):
        Q=p
        while Q<=(d**3*2**d)**d:Q*=p
        for k in range(d//2+1,d+1):
            # Arrange p^a | choose(mQ+i,k) by clearing the p-part of D.
            i=k//2
            D=k*comb(k-1,i)
            m=1
            while D%(m*p)==0:m*=p
            n=m*Q+i
            t=comb(n,k)
            if t>Q**d:continue
            assert t%Q==0
            pairs=list(half(t,d))
            assert [(x,j) for x,j in pairs if 2*j>d]==[(n,k)]
            assert multiplicity(pairs)<=2*(d//2+1)
            for x,j in pairs:residue(x,j,p,Q)
            tests+=1
print(599,'constructed targets',tests)
