"""ID 219. Integer supporting planes for the exact rational construction."""
from fractions import Fraction as Q
from math import lcm

def witness(n):
    v=2**n
    size=2**v
    pts=[]
    for s in range(size):
        u=Q(s+1,100*size)
        x,z=(1-u*u)/(1+u*u),2*u/(1+u*u)
        a,b=[(z,x), (x,z), (-x,z), (z,-x)][(s&1)+2*(s>>(v-1))]
        pts.append((a,b))
        assert a*a+b*b==1
    assert len(set(pts))==size
    tests=0
    for s,(a,b) in enumerate(pts):
        for i in range(v):
            if s>>i&1:
                continue
            h=i.bit_count()
            if 0<h<n:
                weights=[(2+a)/(2*h) if i>>j&1 else -(2-a)/(2*(n-h)) for j in range(n)]
                assert sum(weights)==a
                last=b
            else:
                weights=[Q(1 if i else -1,n)]*n
                last=Q(1)
            den=lcm(*(x.denominator for x in weights+[last]))
            w=[int(x*den) for x in weights]
            z=int(last*den)
            val=[16*n*sum(x for j,x in enumerate(w) if k>>j&1) for k in range(v)]
            base=val[i]+sum(w)*a+z*b
            for t,(x,y) in enumerate(pts):
                lim=base-sum(w)*x-z*y
                for k in range(v):
                    if t>>k&1:
                        assert val[k]<lim
                        tests+=1
    assert tests==(v*size//2)**2
    print('219 dimension parameter, masks, strict comparisons',n,size,tests)

if __name__=='__main__':
    for n in (1,2,3):
        witness(n)
