"""Finite character sum and dimension-polynomial calculation."""
from itertools import product
from math import comb,factorial
from collections import Counter

def fourier(d,n):
    # Odd modulus 3 for n<=5. Use omega+omega^-1=-1.
    assert n<=5
    pairs=[(i,j) for i in range(n) for j in range(i+2,n+1,2)]
    g=list(product(range(3),repeat=d))
    size=3**d
    total=0
    for z in product(g,repeat=len(pairs)):
        coeff=1
        phase=[[0]*d for _ in range(n)]
        for (a,b),h in zip(pairs,z):
            if not any(h):coeff*=size-1;continue
            coeff*=-1
            for i in range(a,b):
                for j,v in enumerate(h):phase[i][j]+=v
        for row in phase:
            coeff*=sum(2 if x%3==0 else -1 for x in row)
            if coeff==0:break
        total+=coeff
    result,rem=divmod(total,size**len(pairs))
    assert rem==0
    return result

def patterns(n):
    counts=Counter()
    def visit(i,k,x):
        counts[i,k]+=1
        if i==n:return
        for j in range(k+1):
            step=(2*n+1)**j
            for y in ((x+step,) if j==k else (x-step,x+step)):
                if y in seen:continue
                seen.add(y)
                visit(i+1,max(k,j+1),y)
                seen.remove(y)
    seen={0}
    visit(0,0,0)
    return counts

N=9
a=patterns(N)
def c(n,d):
    return sum(a[n,k]*comb(d,k)*factorial(k)*2**k for k in range(n+1))
for n in range(6):
    for d in range(3):
        assert c(n,d)==fourier(d,n)
for n in range(N+1):
    row=[a[n,k] for k in range(n+1)]
    assert row[-1]==1
    assert c(n,2)==[1,4,12,36,100,284,780,2172,5916,16268][n]
    if n>=6:
        def err(d):
            q=2*d
            return c(n,d)-q*(q-1)**(n-1)+(n-3)*q*(q-2)*(q-1)**(n-4)+(4*(n-5)-(n-4))*q**(n-3)
        v=list(map(err,range(n+1)))
        for _ in range(n-3):v=[y-x for x,y in zip(v,v[1:])]
        assert not any(v)
    print(581,n,row)
