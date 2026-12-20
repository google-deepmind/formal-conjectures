"""ID 471. Exact characteristic-zero interpolation, modular coprimality certificate."""
from math import factorial


def cross(r,s):
    return [r[i]*s[j]-r[j]*s[i] for i,j in [(1,2),(2,0),(0,1)]]


def columns(t,u):
    y0,z0 = 4*u+3,-126*u*u-189*u-71
    x,y,z = t,y0+t*(u-y0),z0+t*(1-3*u-z0)
    h,j = 1+2*x*y,2+3*x*y
    def d(dx,dy,dz):
        dh,dj=2*(x*dy+y*dx),3*(x*dy+y*dx)
        return (3*h*h*dh*z+h**3*dz+4*(2*y*dy*h*j+y*y*dh*j+y*y*h*dj),
                dy+3*((dx*h*h+2*x*h*dh)*z+x*h*h*dz)+12*((dx*y*y+2*x*y*dy)*j+x*y*y*dj),
                -dx+6*x*dx*y+3*x*x*dy+3*x*x*dx*z+x**3*dz)
    v=d(1,u-y0,1-3*u-z0)
    return cross(v,d(0,1,0))+cross(v,d(0,0,1))


def interpolate(values):
    # Newton forward differences. Return ordinary integer coefficients.
    c=[0]*len(values)
    basis=[1]
    while values:
        k=len(basis)-1
        a,rem=divmod(values[0],factorial(k))
        assert not rem
        for i,b in enumerate(basis):
            c[i]+=a*b
        basis=[p-k*q for p,q in zip([0]+basis,basis+[0])]
        values=[b-a for a,b in zip(values,values[1:])]
    while c and not c[-1]:
        c.pop()
    return c


def det(rows):
    # Laplace expansion by the first row.
    if len(rows)==1:
        return rows[0][0]
    return sum((-1)**i*x*det([row[:i]+row[i+1:] for row in rows[1:]])
               for i,x in enumerate(rows[0]) if x)


def minors(u):
    coeffs=[interpolate(list(col)) for col in zip(*(columns(t,u) for t in range(12)))]
    rows=[[col[i] if len(col)>i else 0 for col in coeffs] for i in range(1,12)]
    return det(rows[:6]),det(rows[-6:])


def reduce_poly(c,p):
    c=[x%p for x in c]
    while c and not c[-1]:
        c.pop()
    return c


def check(f,g,p):
    assert all(p%d for d in range(2,p))
    a,b=reduce_poly(f,p),reduce_poly(g,p)
    assert len(a)==len(f) and len(b)==len(g)
    while b:
        while len(a)>=len(b):
            m=a[-1]*pow(b[-1],-1,p)
            for i,v in enumerate(reversed(b)):
                a[-i-1]-=m*v
            a=reduce_poly(a,p)
        a,b=b,a
    assert len(a)==1
    print('471: degrees',len(f)-1,len(g)-1,'mod',p,'gcd degree',len(a)-1)


if __name__=='__main__':
    f,g=map(lambda col:interpolate(list(col)),zip(*(minors(u) for u in range(40))))
    assert f[0]==85470392176597888446522286080
    for p in (101,103,107):
        check(f,g,p)
