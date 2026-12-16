"""ID 101. Exact finite check of the four projection argument."""
from itertools import product

def check(p):
    coords=list(product(range(p),repeat=2))
    directions=[(1,0),(0,1),(1,-1),(1,1)]
    conics=[]
    for i in range(3):
        for v in product(range(p),repeat=5-i):
            a,b,c,d,e,f=(0,)*i+(1,)+v
            if (4*a*c*f+b*d*e-a*e*e-c*d*d-b*b*f)%p==0:
                continue
            pts=[(x,y) for x,y in coords if (a*x*x+b*x*y+c*y*y+d*x+e*y+f)%p==0]
            assert p-1<=len(pts)<=p+1
            signatures=[]
            for u,w in directions:
                # dual quadratic on lines ux+wy=t, scaled by a nonzero constant
                poly=((4*a*c-b*b)%p, -2*(u*(b*e-2*c*d)+w*(b*d-2*a*e))%p,
                      ((4*c*f-e*e)*u*u+2*(d*e-2*b*f)*u*w+(4*a*f-d*d)*w*w)%p)
                fibres=[sum((u*x+w*y-t)%p==0 for x,y in pts) for t in range(p)]
                if (a*w*w-b*u*w+c*u*u)%p==0:
                    assert max(fibres)<=1 and min(fibres)>=0
                    signatures.append(None)
                else:
                    assert any(poly[:2])
                    chi=tuple((0 if z%p==0 else 1 if pow(-z,(p-1)//2,p)==1 else -1)
                              for t in range(p) for z in [poly[0]*t*t+poly[1]*t+poly[2]])
                    assert [1+t for t in chi]==fibres
                    signatures.append(chi)
            conics.append((set(pts),signatures))
    assert len(conics)==p**5-p**2
    # Count how many directions are needed, allowing accidental character coincidences.
    keys={}
    for pts,sigs in conics:
        for i in range(1,5):
            keys[tuple(sigs[:i])]=keys.get(tuple(sigs[:i]),0)+1
    pairs=[]
    for i in range(1,5):
        pairs.append(sum(count*keys.get(tuple(None if a is None else tuple(-b for b in a)
                          for a in key),0) for key,count in keys.items() if len(key)==i))
    assert pairs[-1]==0
    print('101 p, nonsingular conics, ordered cancellations after 1 to 4 projections',p,len(conics),pairs)

for p in (5,7):
    check(p)
