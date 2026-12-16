"""ID 275. Integer interpolation checks after clearing all denominators."""
from itertools import product

def norm(v):
    return sum(x*x for x in v)

def left_columns(u):
    a,b,c,d=u
    return (u,(-b,a,d,-c),(-c,-d,a,b),(-d,c,-b,a))

def dot(u,v):
    return sum(x*y for x,y in zip(u,v))

if __name__=="__main__":
    # Each coordinate degree <= 2 in the orthogonality identity.
    for u in product(range(-1,2),repeat=4):
        cols=left_columns(u)
        for i,j in product(range(4),repeat=2):
            assert dot(cols[i],cols[j])==(norm(u) if i==j else 0)
    # Degrees in x,y <= 16 separately. Degrees in t <= 4.
    for x,y,t in product(range(-8,9),range(-8,9),range(-2,3)):
        D=x*x+y*y
        M=1+x*x*y*y*(D-3)
        f=x*(1-y*y)
        g=y*(1-x*x)
        h=x*y*(D-2)
        nums=(x*f+y*g,x*g-y*f,x*h,y*h)
        assert norm(nums)==D*D*M
        for i,a in enumerate(nums):
            tail=nums[:i]+nums[i+1:]
            # F: denominator 4 D^2. First coordinate 2(D t^2+a).
            lhs=4*D*D*(t**4+M)+(2*D+a)**2*t*t
            assert lhs==norm([2*(D*t*t+a),(2*D-a)*t]+[2*z for z in tail])
            # G: denominator D^4. Orthogonal vectors V and V*i.
            P=(0,)+tail
            Q=left_columns(P)[1]
            rhs=[D*D*t*t+a*a]+[D*t*z+a*w for z,w in zip(P,Q)]
            assert (t*t+M)*(t*t*D*D+a*a)*D*D==norm(rhs)
    print("81 quaternion inputs, 1445 grid points, 11560 quartic checks")
