"""ID 310. Integral exterior-product certificate at t=1 and two nearby fibers."""
from itertools import combinations as choose, permutations
from fractions import Fraction as F
from math import lcm

indices = tuple(range(7))
edges = list(choose(indices, 2))

def sign(xs):
    return (-1)**sum(x>y for i,x in enumerate(xs) for y in xs[i+1:])

def det3(v, ids):
    i,j,k=ids
    return sum(sign(p)*v[i][p[0]]*v[j][p[1]]*v[k][p[2]]
               for p in permutations(ids))

def certificate(t):
    # Y has entries 1 on the superdiagonal, t in the bottom left.
    coeff = {0:1, 1:1, 2:2, 3:-1, -3:-1, -2:F(1,2), -1:1}
    def entry(i,j):
        k=(j-i+3)%7-3
        return coeff[k]*t**((i+k)//7)
    v=[[entry(i,j) for j in indices] for i in indices]
    assert all(v[i][j]*v[j][i]==1 for i in indices for j in indices)
    def cycle(i,j,k):
        return v[i][j]*v[j][k]*v[k][i]
    T={(i,j,k):cycle(i,j,k)-cycle(i,k,j)
       for i in indices for j in indices for k in indices}
    scale=lcm(*(x.denominator for x in T.values()))
    A={key:int(value*scale) for key,value in T.items()}
    Q=[[0]*7 for i in indices]
    for e in edges:
        for f in edges:
            if set(e)&set(f):
                continue
            g=tuple(sorted(set(indices)-set(e+f)))
            c=sign(e+f+g)*A[g]
            for i in indices:
                for j in indices:
                    Q[i][j]+=c*A[(i,)+e]*A[(j,)+f]
    assert Q==list(map(list,zip(*Q)))
    # Bareiss elimination, pivots are successive leading principal minors.
    if t==1:
        print("310 scale and first Gram row",scale,Q[0])
    prev=1
    pivots=[]
    for i in indices:
        p=Q[i][i]
        assert p>0
        pivots.append(p)
        for j in range(i+1,7):
            for k in range(i+1,7):
                val=p*Q[j][k]-Q[j][i]*Q[i][k]
                assert val%prev==0
                Q[j][k]=val//prev
        prev=p
    if t==1:
        print("310 leading minors",pivots)
    # Test N(a)s3(m/a) on an explicit line by principal minors and contraction.
    b=[F(1)]*7
    samples=[]
    for u in range(7):
        a=[F(i+1+u) for i in indices]
        z=[[v[i][j]*(a[i]*b[j]-b[i]*a[j])/a[j] for j in indices]
           for i in indices]
        s3=sum(det3(z,ids) for ids in choose(indices,3))
        assert s3==-sum(T[i,j,k]*a[i]*b[j]*b[k]**2/a[k] for i,j,k in T)
        N=1
        for ai in a:
            N*=ai
        samples.append(N*s3)
    for _ in range(5):
        samples=[y-x for x,y in zip(samples,samples[1:])]
    assert not any(samples)
    print("310 t",t,"positive definite, seven minor identities pass")

for t in [F(1),F(99,100),F(101,100)]:
    certificate(t)
