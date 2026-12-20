"""ID 483. Exact finite certificates for an unbounded bipartite graph class."""
from math import comb
from fractions import Fraction as F

def star(*lengths):
    E=[]
    for k in lengths:
        v=0
        for _ in range(k):
            E.append((v,len(E)+1))
            v=len(E)
    return E

def bridge(d):
    E=[(i,i+1) for i in range(d)]
    return E+[(0,d+1),(0,d+2),(d+2,d+3),(d,d+4),(d,d+5)]

def cycle(n):
    return [(i,(i+1)%n) for i in range(n)]+[(0,n)]

def det(E,t):
    # det(q*t I - q*A), where q is the denominator of t.
    n=1+max(max(e) for e in E)
    A=[[0]*n for _ in range(n)]
    for i in range(n):
        A[i][i]=t.numerator
    for i,j in E:
        A[i][j]=A[j][i]=-t.denominator
    old={0:1}
    for row in A:
        new={}
        for mask,c in old.items():
            for j,a in enumerate(row):
                if not a or mask & (1<<j):
                    continue
                sign=(-1)**bin(mask>>(j+1)).count('1')
                index=mask|(1<<j)
                new[index]=new.get(index,0)+sign*a*c
        old=new
    return old.get(2**n-1,0)

def mahler_poly(E):
    # Each matching of size s contributes (-1)^s X^s (1+X)^(n-2s) for a tree.
    n=len(E)+1
    a=[0]*(n+1)
    def visit(i,V):
        if i==len(E):
            s=len(V)//2
            for j in range(n-2*s+1):
                a[s+j]+=(-1)**s*comb(n-2*s,j)
            return
        visit(i+1,V)
        u,v=E[i]
        if u not in V and v not in V:
            visit(i+1,V|{u,v})
    visit(0,set())
    return a

T=star(1,2,6)
assert mahler_poly(T)==[1,1,0,-1,-1,-1,-1,-1,0,1,1]
z=F(2007,1000)
assert det(T,F(2))<0<det(T,z)
print("483 E10 determinants",det(T,F(2)),det(T,z))
cases=[star(1,3,4),star(2,2,3),star(1,1,1,2),star(1,1,1,1,1)]
cases.extend(bridge(d) for d in range(1,5))
cases.extend(cycle(n) for n in (4,6,8))
cases.extend(T+[(v,10)] for v in range(10))
Ds=[det(E,z) for E in cases]
assert all(d<0 for d in Ds)
print("483 obstructions",len(Ds),"scaled determinants",Ds)

# Independent search: all incidence blocks up to 3 by 4, with arbitrary isolates.
# A connected component that has spectral radius > 2 and <= z would have
# det(2I-A)<0 and det(zI-A)>=0 if it had only one eigenvalue above 2.
# For these blocks trace(CC^T) <= 12, but a direct PSD test is simpler.
def psd(E,t):
    n=1+max(max(e) for e in E)
    A=[[0]*n for _ in range(n)]
    for i in range(n):
        A[i][i]=t.numerator
    for i,j in E:
        A[i][j]=A[j][i]=-t.denominator
    for k in range(n):
        x=A[k][k]
        if x<0: return False
        if x==0:
            if any(A[k][k+1:]):return False
            continue
        for i in range(k+1,n):
            for j in range(k+1,n):
                A[i][j]=x*A[i][j]-A[i][k]*A[k][j]
    return True

winners=0
for mask in range(1,4096):
    E=[(i,3+j) for i in range(3) for j in range(4) if mask>>(4*i+j)&1]
    if not psd(E,F(2)):
        assert not psd(E,z)
        winners+=1
print("483 blocks out of 4096 above 2",winners,"in (2, 2.007]",0)
