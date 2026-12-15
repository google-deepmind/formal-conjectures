"""062. Exact decision on rational widths. Exponential or worse, for very small cases only."""
from fractions import Fraction as Q
from itertools import product, count, chain


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def feasible(rows,n):
    # Strict inequalities a.x < b, integer data after clearing width.
    if not n:
        return all(b>0 for a,b in rows)
    pos,neg,zero=[],[],set()
    for a,b in rows:
        if a[-1]==0:
            zero.add((a[:-1],b))
        elif a[-1]>0:
            pos.append((a,b))
        else:
            neg.append((a,b))
    for a,b in pos:
        for c,d in neg:
            zero.add((tuple(a[-1]*v-c[-1]*u for u,v in zip(a[:-1],c[:-1])),
                      a[-1]*d-c[-1]*b))
    return feasible(zero,n-1)

def avoids(B,e):
    # B is a tuple of integer columns. Open (-1,1)^d maps onto the torus image.
    d=len(B)
    if not d:
        return True
    bounds={(tuple(s*int(i==j) for i in range(d)),1) for j in range(d) for s in (-1,1)}
    A=list(zip(*B))
    a,b=e.numerator,e.denominator
    def visit(i,rows):
        if i==len(A):
            return True
        H=sum(map(abs,A[i]))
        for z in range(-H,H):
            child=rows | {(tuple(b*t for t in A[i]),b*(z+1)-a),
                          (tuple(-b*t for t in A[i]),-b*z-a)}
            if feasible(child,d) and visit(i+1,child):
                return True
        return False
    return not visit(0,bounds)

def val(f,x):
    r=0
    for a in reversed(f):
        r=r*x+a
    return r

def cert(f,D,normals):
    # Each coordinate polynomial has degree < deg(f), common denominator D.
    d=len(f)-1
    for x,y in normals:
        r=[0]*(2*d-1)
        for i,j in product(range(d),repeat=2):
            r[i+j]+=x[i]*x[j]+y[i]*y[j]
        r[0]-=D*D
        for i in reversed(range(d,len(r))):
            a=r[i]
            r=[t*f[-1] for t in r]
            for j,c in enumerate(f):
                r[i-d+j]-=a*c
        if any(r):
            return False
    return True

def realizable(H,m):
    # Try a small quadratic certificate before the exhaustive search.
    if m==3:
        rows=[((2,0),(0,0)),((-1,0),(0,1)),((-1,0),(0,-1))]
        cols=[(2,-1,-1),(0,1,-1)]
        if (all(dot(h,v)==0 for h in H for v in cols)
                and val((-3,0,1),1)*val((-3,0,1),2)<0
                and cert((-3,0,1),2,rows)):
            return True
    # Exact compact rejection and algebraic acceptance, run in tandem.
    for n in count(1):
        grid=2*n+1
        possible=[v for v in product(range(-grid,grid+1),repeat=m)
                  if all(2*abs(dot(h,v))<=sum(map(abs,h)) for h in H)]
        if not any(all(abs(a*a+b*b-grid*grid)<=2*grid for a,b in zip(x,y))
                   for x in possible for y in possible):
            return False
        for d in range(1,n+1):
            space=[v for v in product(range(-n,n+1),repeat=m) if all(dot(h,v)==0 for h in H)]
            for f in product(range(-n,n+1),repeat=d+1):
                if not f[-1]:
                    continue
                values=[val(f,Q(i,n)) for i in range(-n*n,n*n+1)]
                if min(values)>=0 or max(values)<=0:
                    continue
                for D in range(1,n+1):
                    for cols in product(space,repeat=2*d):
                        if cert(f,D,zip(zip(*cols[:d]),zip(*cols[d:]))):
                            return True

def restrict(B,h):
    c=[dot(h,v) for v in B]
    j=next(i for i,x in enumerate(c) if x)
    return tuple(tuple(c[j]*x-c[i]*y for x,y in zip(v,B[j]))
                 for i,v in enumerate(B) if i!=j)

def bound(m,delta):
    assert 0<delta<=Q(1,2)
    for n in count(1):
        if (1-4*delta**2)**n*(2*n+1)**m<1:
            return n

def decision(m,e):
    assert isinstance(e,Q) and e>0 and m>0
    if e>=Q(1,2):
        return True
    if m<=2:
        return False
    if m>=4 and e>=Q(1,3):
        return True
    if m<=5 and e<Q(1,3):
        return False
    def visit(B,H):
        if not B:
            return False
        if avoids(B,e):
            return realizable(H,m)
        j=1
        while avoids(B,e+Q(1,2**j)):
            j+=1
        n=bound(m,Q(1,2**j))
        for h in chain([(1,)*m],product(range(-n,n+1),repeat=m)):
            if any(dot(h,v) for v in B) and visit(restrict(B,h),H+(h,)):
                return True
        return False
    return visit(tuple(tuple(int(i==j) for i in range(m)) for j in range(m)),())

def minimum(e):
    for m in count(1):
        if decision(m,e):
            return m

if __name__=='__main__':
    assert __debug__
    I=((1,0,0),(0,1,0),(0,0,1))
    W=restrict(I,(1,1,1))
    assert cert((-3,0,1),2,[((2,0),(0,0)),((-1,0),(0,1)),((-1,0),(0,-1))])
    assert val((-3,0,1),1)*val((-3,0,1),2)<0
    assert realizable(((1,-1),),2) and not realizable(((1,0),),2)
    for b in range(1,16):
        for a in range(b+1):
            e=Q(a,b)
            assert avoids(W,e)==(3*a>=b)
            assert avoids(I,e)==(2*a>=b)
    for p in range(1,63):
        for w in range(p+1):
            h=max(0,p-3*w-1)
            assert h*(h-1)==sum(all(w<x<p-w for x in (a,b,(-a-b)%p))
                               for a in range(p) for b in range(p))
    print('062 LP checks 270, grid checks 2015, frequency cutoff at m=3 delta=1/6',bound(3,Q(1,6)))
    print('062 exact minima at 1/3, 5/12, 1/2',*[minimum(x) for x in [Q(1,3),Q(5,12),Q(1,2)]])
