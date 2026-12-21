from math import isqrt
def primes(n):
    s=bytearray([1])*(n+1)
    for p in range(2,isqrt(n)+1):
        if s[p]:
            s[p*p::p]=bytes((n-p*p)//p+1)
    return (p for p in range(2,n+1) if s[p])
def Q(a,p):
    assert a%p
    x=pow(a,p-1,p*p)
    assert x%p==1
    return (x-1)//p
def orbit(x,p):
    assert x%p not in (0,p-1)
    return {t for z in (x,-1-x) for t in (z%p,pow(z,-1,p),(-1-pow(z,-1,p))%p)}
def F(x,p):
    u=pow(x+1,p,p*p)-pow(x,p,p*p)-1
    assert u%p==0
    return u//p%p
