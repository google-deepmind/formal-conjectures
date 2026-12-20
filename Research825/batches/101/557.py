"""Enumerate quasiperfect completions by two arbitrary new prime powers."""
from itertools import combinations
from math import gcd,prod
from bisect import bisect_right
from collections import Counter

def geom(p,x):
    return (p*x-1)//(p-1)

def evens(p,b):
    x=p*p
    while x<=b:
        yield x
        x*=p*p

def finish(A,S,r):
    D=2*A-S
    if D<=0:return
    q=(2*A-1)//D
    if q!=r or q<3:return
    t=2*A-D*q
    if (S+q-1)%t:return
    y=(S+q-1)//t
    if y<q*q:return
    u=y
    while u%(q*q)==0:u//=q*q
    if u==1:
        assert S*geom(q,y)==2*A*y+1
        raise AssertionError((A,q,y))

M=1000000
sieve=bytearray([1])*(M+1)
for p in range(2,1001):
    if sieve[p]:
        sieve[p*p::p]=bytes(len(range(p*p,M+1,p)))
ps=[p for p in range(3,M+1) if sieve[p]]
c=Counter()
pool=[(17,2),(23,4),(31,6),(41,2),(43,4),(47,6),(61,6),
      (67,4),(71,2),(79,4),(83,4),(89,2),(103,4),(107,4),(167,2)]
for extra in combinations(pool,4):
    seed=((3,4),(5,6))+extra
    A=prod(p**e for p,e in seed)
    S=prod(geom(p,p**e) for p,e in seed)
    D=2*A-S
    if D<=0 or gcd(A,S)>1 or 2*A>180*D:continue
    c["cores"]+=1
    for p in ps:
        if S*p*p<=2*A*(p-1)**2:break
        if A*S%p==0:continue
        if D*p<2*A:
            for x in evens(p,(S-1)//(2*A-D*p)):
                B,T=A*x,S*geom(p,x)
                q=(2*B-1)//(2*B-T)
                if q>p and A%q:
                    c["one"]+=1
                    # Testing even composite q here is safe for exclusion.
                    finish(B,T,q)
            continue
        L=(2*A*(p-1)-1)//(D*p-2*A)
        assert L<=M,L
        for q in ps[bisect_right(ps,p):bisect_right(ps,L)]:
            if A*S%q==0:continue
            if S*geom(p,p*p)*geom(q,q*q)>2*A*p*p*q*q+1:continue
            c["pairs"]+=1
            V=(p-1)*(q-1)
            I=S*p*q-2*A*V
            b=(S*(p+q)+V)//I
            for r,t in ((p,q),(q,p)):
                for x in evens(r,b):
                    c["powers"]+=1
                    finish(A*x,S*geom(r,x),t)
    else: raise AssertionError("p bound")
print(557,c)
