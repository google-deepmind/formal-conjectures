"""Audit the two-vertex cycle calculation in the Klein bottle group."""
from itertools import product
from collections import Counter

e=(0,0)
def mul(g,h):return (g[0]+(-h[0] if g[1]%2 else h[0]),g[1]+h[1])
def inv(g):return (g[0] if g[1]%2 else -g[0],-g[1])
def times(*gs):
    v=e
    for g in gs:v=mul(v,g)
    return v

x,y=(0,1),(1,1)
assert x!=y and mul(x,x)==mul(y,y) and mul(x,y)!=mul(y,x)
labels=list(product(range(-1,2),repeat=2))
coeff=[(a,b,c,d) for a,b,c,d in product((-3,-2,-1,1,2,3),repeat=4)
       if abs(a*d-b*c)==1]
stats=Counter()
for p,q,r,s in product(labels,repeat=4):
    # Match p,s. Normalize the two loops then the edge 0 -> 1.
    t=times(inv(p),q)
    left=[inv(p),times(t,inv(s))]
    right=[e,inv(t)]
    G=[[p,q],[r,s]]
    H=[[times(left[i],G[i][j],right[j]) for j in range(2)] for i in range(2)]
    z=H[1][0]
    assert H==[[e,e],[z,e]]
    if z!=e:
        # In Z[<z>] the two powers are distinct. Both coefficients are nonzero.
        stats["two terms"]+=len(coeff)
        continue
    for a,b,c,d in coeff:
        det=a*d-b*c
        A=[[a,b],[c,d]]
        B=[[d*det,-b*det],[-c*det,a*det]]
        # Inverse of the original labelled matrix is right * B * left.
        K=[[mul(right[i],left[j]) for j in range(2)] for i in range(2)]
        for U,V,M,N in ((A,B,G,K),(B,A,K,G)):
            for i,j in product(range(2),repeat=2):
                out=Counter()
                for k in range(2):
                    out[mul(M[i][k],N[k][j])]+=U[i][k]*V[k][j]
                assert {g:v for g,v in out.items() if v}==({e:1} if i==j else {})
        stats["explicit inverse"]+=1
assert sum(stats.values())==len(coeff)*len(labels)**4
print(656,"unimodular augmentations",len(coeff),sorted(stats.items()))
# The 3-term scalar lies outside both the cycle test and torsion-free domain.
u=(1,-1,1,0,0)
v=(0,1,1,0,-1)
assert [sum(u[j]*v[(i-j)%5] for j in range(5)) for i in range(5)]==[1,0,0,0,0]
print(656,"C5 negative control",u,v)
