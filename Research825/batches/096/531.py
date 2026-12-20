"""Rigorous decimal prefix and overlapping collision test for pi."""
from collections import Counter
from decimal import Decimal
from math import comb

def split(a,b,q):
    # For r_i=-(2i+1)/((2i+3)q^2) return product P/Q and
    # (1+r_a+...+r_a*...*r_(b-2))=T/Q.
    if b==a+1:
        Q=(2*a+3)*q*q
        return -(2*a+1),Q,Q
    m=(a+b)//2
    P,Q,T=split(a,m,q)
    p,v,t=split(m,b,q)
    return P*p,Q*v,T*v+P*t

def rad(q,n,scale):
    p,v,t=split(0,n,q)
    # Even partial sum is low, adding the next positive term is high.
    assert n%2==0 and p>0
    return scale*t//(q*v),scale*(t+p)//(q*v)+1

places=100004
scale=10**(places+8)
a,b=rad(5,72000,scale)
c,d=rad(239,22000,scale)
lo=16*a-4*d
hi=16*b-4*c
assert lo//10**8==hi//10**8
digits=str(Decimal(lo//10**8))[1:]
assert len(digits)==places and digits.startswith('141592653589793238462643383279')
print('531 certified prefix digits, bracket width in guard units',len(digits),hi-lo)
for k in range(1,6):
    n=10**k
    counts=Counter(digits[i:i+k] for i in range(n))
    pairs=sum(c*c for c in counts.values())
    assert pairs==n+2*sum(comb(c,2) for c in counts.values())
    assert sum(counts.values())==n
    print('531 k,n,distinct,max multiplicity,ordered collisions',k,n,len(counts),max(counts.values()),pairs)

# A sparse edit can create many collisions.
for j in range(2,7):
    n=10**j
    z=n//j
    assert (z-j+1)**2>n
    print('531 sparse edit n,zero run,guaranteed collisions',n,z,(z-j+1)**2)

# Independent modular count, without converting the Machin sums to digits.
from bisect import bisect_left
for k in range(1,4):
    n=10**k
    p,q,t=split(0,n,5)
    u,v,w=split(0,n,239)
    A=16*t*239*v-4*w*5*q
    Q=5*q*239*v
    assert (16*p*239*v+4*u*5*q)*10**(n-1)*n < Q
    residues=sorted(n*(pow(10,j,Q)*A%Q) for j in range(n))
    doubled=residues+[z+n*Q for z in residues]
    pairs=n+2*sum(bisect_left(doubled,z+2*Q)-i-1 for i,z in enumerate(residues))
    counts=Counter(digits[i:i+k] for i in range(n))
    exact=sum(c*c for c in counts.values())
    assert exact<=pairs<=7*exact
    print('531 modular count',n,pairs)
