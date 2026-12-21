from math import isqrt

def primes(N):
    s=bytearray([1])*(N+1)
    for i in range(2,isqrt(N)+1):
        if s[i]:s[i*i::i]=bytes((N-i*i)//i+1)
    return [t for t in range(2,N+1) if s[t]]

def power(a,k,m):
    # x^2=a*x+1. Pair (b,c) denotes b+c*x.
    def prod(u,v):
        b,c=u
        d,e=v
        return ((b*d+c*e)%m,(b*e+c*d+a*c*e)%m)
    u,v=(1,0),(0,1)
    while k:
        if k%2:u=prod(u,v)
        v=prod(v,v)
        k//=2
    return u

def V(a,k,m):
    b,c=power(a,k,m)
    return (2*b+a*c)%m

def symbol(a,p):
    x=pow((a*a+4)%p,(p-1)//2,p)
    return -1 if x==p-1 else x

def passes(a,p):
    s=symbol(a,p)
    assert p>2 and s
    return power(a,p-1 if s==1 else 2*p+2,p*p)==(1,0)
