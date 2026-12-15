"""051–052. Integer valuations and exact Bernoulli event weights."""
from itertools import product
from math import comb
from pathlib import Path
import runpy
answer=runpy.run_path(str(Path(__file__).resolve().parents[1]/'009/cover.py'))['answer']

def masks(q,N,k):
    return [sorted({sum(1<<t for t in {(a+i*d)%q for i in range(k)})
                    for a in range(q)}) for d in range(1,N+1)]

def valuation(N,k,q):
    # Keep starts distinct even when their masks coincide.
    rows=[[sum(1<<t for t in {(a+i*d)%q for i in range(k)})
           for a in range(q)] for d in range(1,N+1)]
    B=q**N+1
    powers=[B**i for i in range(q+1)]
    total=0
    for tup in product(*rows):
        u=0
        for a in tup:
            u|=a
        total+=powers[u.bit_count()]
    e=0
    while total%B==0:
        total//=B
        e+=1
    return e,total%B

def probability(N,k,q,b):
    # p = 1/q^b. Count every mask, including all translates.
    rows=masks(q,N,k)
    hist=[0]*(q+1)
    for s in range(1<<q):
        if all(any(s&a==a for a in row) for row in rows):
            hist[s.bit_count()]+=1
    r=next(i for i,v in enumerate(hist) if v)
    u=q**b
    W=sum(v*(u-1)**(q-i) for i,v in enumerate(hist))
    assert u**(q-r)<=W<=comb(q,r)*u**(q-r)
    m=answer(N,k)
    assert r<=m and m*q<=r*(q+(k-1)*N)
    return r,W,u**q

if __name__=='__main__':
    assert __debug__
    for N in range(5):
        for k in range(5):
            q=1+max(k-1,0)*N*(N+1)//2
            e,c=valuation(N,k,q)
            assert e==answer(N,k)
            print('051 N k q e count',N,k,q,e,c)
    for N in range(1,7):
        for k in range(1,5 if N<5 else 4):
            q=2*N+1
            r,W,V=probability(N,k,q,2)
            print('052 N k q r m numerator denominator',N,k,q,r,answer(N,k),W,V)
            if N<=4:
                b=N.bit_length()+1
                probability(N,k,N*b,b)
    assert valuation(2,2,3)[0]==2<answer(2,2)==3
    assert probability(2,2,5,2)[0]==3
    # Count translation classes of optimal marked witnesses directly.
    for N in range(1,5):
        for k in range(1,5):
            D=(k-1)*N*(N+1)//2
            m=answer(N,k)
            count=sum(1 for a in product(*(range(D+1-(k-1)*d)
                        for d in range(1,N+1))) if min(a)==0 and
                        len({x+i*d for d,x in enumerate(a,1) for i in range(k)})==m)
            for q in [D+1,D+2]:
                assert valuation(N,k,q)==(m,count*q)
            print('051 N k marked orbits',N,k,count)
