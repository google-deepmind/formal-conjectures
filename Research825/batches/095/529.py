"""Schreier relations and residual defects for central lifts over D8 and Q8."""
from itertools import product
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

def test(t):
    # i+4j denotes r^i s^j, srs^-1=r^-1, s^2=r^t
    V=range(8)
    def mul(x,y):
        j,k=x>>2,y>>2
        return (x+(-1)**j*y+t*j*k)%4+4*(j^k)
    div={(a,mul(a,b)):b for a,b in product(V,repeat=2)}
    assert len(div)==64
    def unit(a,b):return 0 if a*b==0 else (a-1)*7+b
    def vec(*idx):
        v=[0]*50
        for c in idx:v[abs(c)]+=1 if c>0 else -1
        return tuple(v[1:])
    # si=L_(T a)^-1 T L_a, T a left or right translation by b
    gens=set()
    for a,b,r in product(V,V,range(2)):
        tr=lambda p:(p,b) if r else (b,p)
        u=mul(*tr(a))
        Y=[];D=[]
        for x in V:
            p=tr(mul(a,x))
            y=div[u,mul(*p)]
            Y.append(y)
            D.append((unit(a,x),unit(*p),-unit(u,y),-unit(*tr(a))))
        gens.add((tuple(Y),tuple(D)))
    rows=set()
    obs=set()
    for Y,D in gens:
        assert Y[2]==2
        obs.add(vec(*D[2]))
        for W,E in gens:
            for x in V:
                assert Y[W[x]]==W[Y[x]]
                if W[x]==x and Y[x]==x:continue
                h=vec(*E[x],*D[W[x]],*(-k for k in D[x]+E[Y[x]]))
                if any(h):rows.add(h)
    # columns generate the lattice, reduce in small chunks
    H=Matrix.zeros(49,0)
    data=sorted(rows)
    for i in range(0,len(data),200):
        H=hermite_normal_form(H.row_join(Matrix(data[i:i+200]).T))
    J=hermite_normal_form(H.row_join(Matrix(sorted(obs)).T))
    print("529 t, generators, rows, rank, detects no residual defect",t,len(gens),len(rows),H.cols,J==H)
    assert J==H and H.cols==36
for t in (0,2):test(t)
