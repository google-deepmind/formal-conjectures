"""060. Binary BCH packing checks, exact patching and rational log certificates."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, comb

def mul(a,b,poly):
    s=0
    while b:
        if b&1:
            s ^= a
        b >>= 1
        a <<= 1
        if a >= 16:
            a ^= poly
    return s

def syndrome(a,r):
    z=a
    out=0
    for _ in range(r):
        out=16*out+z
        z=mul(mul(z,a,19),a,19)  # x^4 + x + 1
    return out

def ball(n,r):
    return [sum(1<<j for j in c) for w in range(r+1)
            for c in combinations(range(n),w)]

def pack(n,r):
    H=[syndrome(a,r) for a in range(1,n+1)]
    def check(v):
        out=0
        for j,h in enumerate(H):
            if (v>>j)&1:
                out ^= h
        return out
    C=[v for v in range(1<<n) if not check(v)]
    B=ball(n,r)
    assert len({check(v) for v in B})==len(B)
    S={v^u for v in C for u in B}
    assert len(S)==len(C)*len(B) and len(C)*16**r >= 1<<n
    return C,S

def patch():
    n,r,m=9,2,4
    C,S=pack(n,r)
    U=set(range(1<<n))
    X=set()
    for _ in range(3):
        choice=min(range(1<<n),key=lambda d:len(U-{d^u for u in S}))
        U-={choice^u for u in S}
        X.update(choice^v for v in C)
    assert F(len(U),1<<n)<=(1-F(len(S),1<<n))**3
    Y={0,15} # radius two in four coordinates
    Z={v<<m|w for v in X for w in range(1<<m)}|{v<<m|w for v in U for w in Y}
    B=ball(n+m,r)
    assert len({v^u for v in Z for u in B})==1<<(n+m)
    print('060 patched length, prefix holes, centers, density',n+m,len(U),len(Z),F(len(Z)*len(B),1<<(n+m)))

def atanh2(z):
    # Bounds for log((1+z)/(1-z)).
    assert 0<=z<=F(1,3)
    a=2*sum(z**(2*i+1)/(2*i+1) for i in range(24))
    return a,a+2*z**49/(49*(1-z*z))

def log_bounds(q):
    j=0
    while q>=2:
        q/=2
        j+=1
    return tuple(j*a+b for a,b in zip(atanh2(F(1,3)),atanh2((q-1)/(q+1))))

def compare(r):
    lo,hi=F(r),F((r+1)**2)
    for _ in range(56):
        v=(lo+hi)/2
        a,b=log_bounds(v+1)
        if v<(r+1)*a:
            lo=v
        else:
            assert v>(r+1)*b
            hi=v
    assert (r+1)*log_bounds(lo+1)[0]>lo
    assert (r+1)*log_bounds(hi+1)[1]<hi
    def U(x):
        return (1+x)**(r+1)/x**r
    # Loss from the first stage alone, with an unmodified suffix bound.
    improved=U(hi)*(1-F(1,6*factorial(r)))
    assert improved<U(lo)
    uniform=U(hi)*(1-F(1,4*2**r*factorial(r)))
    assert improved<uniform<U(lo)
    print('060 r, lower millionths of baseline, upper millionths after packing',
          r,int(U(lo)*10**6),-(-improved*10**6//1))

if __name__=='__main__':
    assert __debug__
    for r in (2,3,4):
        for n in range(8,16):
            pack(n,r)
    print('060 checked 24 binary BCH packings')
    patch()
    for r in range(2,11):
        compare(r)
