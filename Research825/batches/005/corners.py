"""Finite checks for 026 in a nonabelian group of order 27."""
from itertools import product
from collections import Counter

F = range(3)
G = list(product(F, repeat=3))
n = len(G)
identity = G[0]

def mul(a,b):
    x,y,z = a
    u,v,w = b
    return ((x+u)%3,(y+v)%3,(z+w+x*v-y*u)%3)

def scale(t,a):
    return tuple((t*x)%3 for x in a)

assert all(mul(a,mul(b,c)) == mul(mul(a,b),c) for a,b,c in product(G,repeat=3))
assert all(scale(0,a)==identity and mul(a,scale(2,a))==identity for a in G)
assert all(scale(i+j,a)==mul(scale(i,a),scale(j,a)) for i,j in product(F,repeat=2) for a in G)
assert all(len({scale(i,a) for a in G})==n for i in [1,2])

def check(A):
    a = len(A)
    naive = sum((mul(g,x),y) in A and (x,mul(g,y)) in A
                for x,y in A for g in G[1:])
    bmz = sum((mul(x,g),y) in A and (x,mul(g,y)) in A
              for x,y in A for g in G[1:])
    hv = sum(sum(k*k for k in Counter(t[i] for t in A).values()) for i in [0,1])
    assert n*hv >= 2*a*a and hv <= naive + (n+1)*a
    # Pull back at every base point, including the zero direction.
    W = 0
    for g in G:
        shifts = {x:[mul(scale(i,g),x) for i in F] for x in G}
        for X,Y in product(shifts.values(),repeat=2):
            B = {(i,j) for i in F for j in F if (X[i],Y[j]) in A}
            W += sum(((i+d)%3,j) in B and (i,(j+d)%3) in B
                     for i,j in B for d in [1,2])
    assert W == 18*(naive+a)
    print("Green18 |A|, naive, BMZ, W",a,naive,bmz,W)
    return naive,bmz

x,y,g = (1,0,0),identity,(0,1,0)
assert check({(x,y),(mul(g,x),y),(x,g)}) == (1,0)
assert check({(x,y),(mul(x,g),y),(x,g)}) == (0,1)
for k in (3,6,9):
    check({(x,y) for i,x in enumerate(G) for j,y in enumerate(G)
           if (31*i + 19*j + i*j + 2*i*i + 3*j*j) % 13 < k})
