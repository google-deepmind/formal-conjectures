"""Finite rank certificates for the generic fibre, characteristic two."""
from itertools import product

# F_8 = F_2[T]/(T^3+T+1), irreducible since it has no root in F_2.
def mul(x,y):
    v=0
    for _ in range(3):
        if y&1:
            v ^= x
        x <<= 1
        if x&8:
            x ^= 11
        y >>= 1
    return v

M=[[mul(i,j) for j in range(8)] for i in range(8)]
inv=[0]+[M[i].index(1) for i in range(1,8)]
# Pack exponents of x,y (z follows by homogeneity) in radix 256.
def add(u,v):
    ans=u.copy()
    for i,c in v.items():
        ans[i]=ans.get(i,0)^c
        if not ans[i]:
            del ans[i]
    return ans

def multiply(u,v):
    out={}
    for i,c in u.items():
        for j,d in v.items():
            out[i+j]=out.get(i+j,0)^M[c][d]
    return {i:c for i,c in out.items() if c}

def insert(B,u):
    while u:
        k=max(u)
        a=u[k]
        if k not in B:
            B[k]={i:M[inv[a]][c] for i,c in u.items()}
            return True
        for i,c in B[k].items():
            u[i]=u.get(i,0)^M[a][c]
            if not u[i]:
                del u[i]
    return False

def dim(n):
    return (7*n*n+3*n+2)//2

x,y,z=256,1,0
a,b,c=[{x+y+z+i:1} for i in (x,y,z)]
X,Y,Z=[{i+3*k:1,4*i:2,i+3*j:4} for i,j,k in ((x,y,z),(y,z,x),(z,x,y))]
G=[a,b,c,X,Y,Z]
I=[a,b,c,add(X,Y),add(Y,Z)]
basis=[ [{0:1}] ]
for n in range(1,18):
    B={}
    for g,v in product(G,basis[-1]):
        insert(B,multiply(g,v))
    assert len(B)==dim(n)
    basis.append(list(B.values()))

for q in (1,2,4,8,16):
    assert 4*(2*q+1)<256
    B={}
    for g in I:
        u=g
        power=1
        while power<q:
            u=multiply(u,u)
            power*=2
        for v in basis[q+1]:
            insert(B,multiply(u,v))
    print(626,'q',q,'rank',len(B),'dimension',dim(2*q+1))
    assert len(B)==dim(2*q+1)
