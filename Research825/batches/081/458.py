"""Inscribed squares. Exact integer systems and finite adversarial tests."""
from itertools import product
from collections import Counter

def corr(z):
    A,B,C,D=z
    return -A+B+D,-A+C+D,-B+C+D,A-B+C
def verify(h,z,t):
    A,B,C,D=z
    a,b,c,d=t
    p=(-h+A,h+a)
    q=(h+B,h+b)
    r=(h+C,-h+c)
    s=(-h+d,-h+D)
    def sq(x,y): return sum((u-v)**2 for u,v in zip(x,y))
    assert tuple(map(sum,zip(p,r)))==tuple(map(sum,zip(q,s)))
    assert sq(p,r)==sq(q,s)
    assert sq(p,q)==sq(q,r)>=(2*h-2*max(map(abs,z)))**2>0
for z in product(range(-3,4),repeat=4):
    assert max(map(abs,corr(z)))<=9
    verify(20,z,corr(z))
assert corr((-3,3,0,3))[0]==9
print("458 offsets checked",7**4)

# Normal coordinates are monotone on each arc. Tangential coordinates reverse twice.
# On each segment a tangential coordinate t_i equals m_i * normal_i + b_i.
arcs=[]
for sign,k in product((-1,1),(3,5)):
    Z=[sign*v for v in (-3,-1,1,3)]
    T=[-10,k,-k,10]
    arcs.append([(Z[i],Z[i+1],T[i],T[i+1]) for i in range(3)])
M=tuple(zip(*(corr(e) for e in ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)))))
def row(i,seg):
    l,r,x,y=seg
    return tuple((r-l)*v-(y-x)*(j==i) for j,v in enumerate(M[i]))+(r*x-l*y,)
def det(R):
    (a,b,c,d),(e,f,g,h),(i,j,k,l),(m,n,o,p)=R
    return ((a*f-b*e)*(k*p-l*o)-(a*g-c*e)*(j*p-l*n)+(a*h-d*e)*(j*o-k*n)
            +(b*g-c*f)*(i*p-l*m)-(b*h-d*f)*(i*o-k*m)+(c*h-d*g)*(i*n-j*m))
def witness(pieces):
    R=[row(i,seg) for i,seg in enumerate(pieces)]
    D=det([r[:4] for r in R])
    if not D:return False
    Z=tuple(det([r[:i]+(r[4],)+r[i+1:4] for r in R]) for i in range(4))
    if D<0:D,Z=-D,tuple(-z for z in Z)
    if not all(min(l,r)*D<=z<=max(l,r)*D for (l,r,x,y),z in zip(pieces,Z)):return False
    T=corr(Z)
    assert all((t-x*D)*(r-l)==(z-l*D)*(y-x) for (l,r,x,y),z,t in zip(pieces,Z,T))
    verify(20*D,Z,T)
    return True
counts=Counter()
for configuration in product(arcs,repeat=4):
    hits=sum(witness(pieces) for pieces in product(*configuration))
    assert hits
    counts[hits]+=1
print("458 configurations by count of nonsingular witness cells",sorted(counts.items()))
