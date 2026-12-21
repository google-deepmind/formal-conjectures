"""Directed integer interval arithmetic. Every endpoint is in units of 10^-100."""
from math import isqrt
D=10**100
def const(k): return k*D,k*D
def div(x,n):
    assert n>0
    return x[0]//n,-(-x[1]//n)
def mul(x,y):
    p=[a*b for a in x for b in y]
    return div((min(p),max(p)),D)
def add(x,y): return x[0]+y[0],x[1]+y[1]
def neg(x): return -x[1],-x[0]
def sub(x,y): return add(x,neg(y))
def atan_inv(n):
    v=const(0)
    for k in range(90):
        v=add(v,div(const((-1)**k),(2*k+1)*n**(2*k+1)))
    return v[0],v[1]+div(const(1),181*n**181)[1]
def log(x):
    # 2 atanh((x-1)/(x+1)), with |ratio| <= 2/3
    a,b=x
    assert 0<a<=b
    u=((a-D)*D//(a+D),-((D-b)*D//(b+D)))
    assert 3*max(map(abs,u))<=2*D
    v=const(0)
    t=u
    for i in range(310):
        v=add(v,div(t,2*i+1))
        t=mul(t,mul(u,u))
    assert 4*D*2**621<3**621
    return 2*v[0]-1,2*v[1]+1
def exp(x):
    assert max(map(abs,x))<=64*D
    u=div(x,64)
    t=v=const(1)
    for i in range(1,81):
        t=div(mul(t,u),i)
        v=add(v,t)
    v=(v[0]-1,v[1]+1)
    for i in range(6): v=mul(v,v)
    return v
pi=sub(mul(const(16),atan_inv(5)),mul(const(4),atan_inv(239)))
L=log(pi)
e=exp(const(1))
r=isqrt(2*D*D)
root=(r,r+1)
def check(i,x):
    assert x[0]<=x[1] and x[1]-x[0]<10**42
    F=10**30
    assert x[0]*F//D==x[1]*F//D
    # Check nonzero coefficient vectors by interval dot products.
    terms=[const(1)]
    for _ in range(3): terms.append(mul(terms[-1],x))
    from itertools import product
    best=None
    for c in product(range(-12,13),repeat=4):
        if not any(c): continue
        lo=sum(min(k*a,k*b) for k,(a,b) in zip(c,terms))
        hi=sum(max(k*a,k*b) for k,(a,b) in zip(c,terms))
        gap=max(lo,-hi)
        assert gap>0
        if best is None or gap<best[0]: best=gap,c
    print(i,'floor(10^30*x)',x[0]*F//D,'closest box',best[1],'min gap units 10^-100',best[0])
