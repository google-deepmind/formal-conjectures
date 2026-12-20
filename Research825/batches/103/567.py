"""ID 567. Integer-only enclosures, continued fractions and exact denominator checks."""
from math import isqrt, lcm
from fractions import Fraction

def tails(m):
    # W_j = sum_{i=j}^m binom(m,i)
    c, w = 1, 1 << m
    for j in range(1,m+1):
        w -= c
        yield j, w
        c = c*(m+1-j)//j
    assert w == 1 and c == 1

def enclosure(m):
    s = sum(((-1)**(j-1)*w << m)//(j**7) for j,w in tails(m))
    return 64*s, 64*(s+m+2**m), 63*4**m

def bracket(m, bound):
    lo, hi, d = enclosure(m)
    a, b = 0,1
    c, f = 1,0
    u,v = lo,d
    i=0
    while v:
        t, w = divmod(u,v)
        u,v = v,w
        a,b,c,f = c,f,a+t*c,b+t*f
        i += 1
        if not b: continue
        if a*f > c*b:
            l,r,s,t = c,f,a,b
        else:
            l,r,s,t = a,b,c,f
        assert s*r-l*t == 1
        if r+t>bound and l*d < lo*r and hi*t < s*d:
            print(567,'m, convergents read, denominator digit counts',m,i,len(str(r)),len(str(t)))
            return l,r,s,t
    raise AssertionError('no certificate')

small = bracket(1024,10**145)
big = bracket(8192,10**1200)
a,b,c,d=small
e,f,g,h=big
assert a*f < b*e and c*h>d*g

for k in range(3,10):
    m=2**k
    M=lcm(*range(1,m+1))**7
    num=sum((-1)**(j-1)*w*(M//j**7) for j,w in tails(m))
    D=Fraction(64*num,63*M*2**m).denominator
    assert D & -D == 2**(m+7*k-6)
    for p in range(isqrt(m)+1,m+1):
        if not all(p%i for i in range(2,isqrt(p)+1)): continue
        h,r=divmod(m,p)
        A=sum((-1)**(j-1)*Fraction(w,j**7) for j,w in tails(h))
        assert A>0
        assert (num*A.denominator - (M//p**7)*2**r*A.numerator)%p==0
        if p not in (3,7):
            assert (D%(p**7)==0)==(A.numerator%p!=0)
    print(567,'m, denominator bits',m,D.bit_length())
