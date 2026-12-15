"""ID 046. Exact constants, threshold certificate, and a complete dilation check."""
from math import factorial, isqrt
from fractions import Fraction as Q


def bounds():
    # A partial sum proves exp(.6932)>2 and hence 1420*ln(2)<985.
    u = Q(6932,10000)
    assert sum(u**j/factorial(j) for j in range(10)) > 2 and 1420*u < 985
    assert sum(Q(10**j,factorial(j)) for j in range(20)) > 10000
    for n in range(100,985):
        b=100*(n+1)
        assert 2**142*n*(b-9999)**(n-1) < 2*b**(n-1)
    p=(2**70-309)*2**72+1
    assert p<2**142 and pow(3,(p-1)//2,p)==p-1
    print("Green32 log: 885 bounds, prime",p)
    assert 2**400 * 101**502 < factorial(502)
    assert Q(1,2**202)-Q(1,2**400)-Q(400,2**220) > Q(1,2**203)
    print("Green32 log: positive probability above 2^-203 before discarding c=0")


def concrete():
    p=65537
    assert all(p%i for i in range(2,isqrt(p)+1))
    # ln p = 16 ln 2 + ln(1+2^-16), with the last term in (0,2^-16).
    lo=sum(2*Q(1,3)**(2*j+1)/(2*j+1) for j in range(15))
    hi=lo+3*Q(1,3)**31
    a,b=160*lo,160*hi+Q(10,65536)
    assert int(a)==int(b)==110
    L=int(100*p/b)
    assert L==int(100*p/a)
    A={pow(x,3,p) for x in range(110)}
    assert len(A)==110
    def gap(c):
        B=sorted(c*x%p for x in A)
        return max(y-x-1 for x,y in zip(B,B[1:]+[p+B[0]]))
    g,c=max((gap(c),c) for c in range(1,(p+1)//2))
    assert g<L
    print("Green32 log: p,n,L,maximum gap,multiplier",p,len(A),L,g,c)


if __name__=="__main__":
    assert __debug__
    bounds()
    concrete()
