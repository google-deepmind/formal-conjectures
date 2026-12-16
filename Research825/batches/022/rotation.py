"""ID 112. Exact product of unions of open polar bands, normalized areas."""
from fractions import Fraction as F
from itertools import combinations_with_replacement

# Directions on the unit semicircle. The half-angle tangent is j/6.
angles = [(F(36-j*j,36+j*j), F(12*j,36+j*j)) for j in range(7)]
angles += [(-c,s) for c,s in reversed(angles[:-1])]
assert all(c*c+s*s==1 for c,s in angles)

def cosgap(A,B):
    # Cosine of minimum angular separation of the two closed intervals.
    if A[1][0]>B[0][0]:
        (x,y),(z,w)=A[1],B[0]
    elif B[1][0]>A[0][0]:
        return cosgap(B,A)
    else:
        return F(1)
    return x*z+y*w

def box(A,B):
    reflected = [(-x,y) for x,y in reversed(B)]
    return -cosgap(A,reflected),cosgap(A,B)

def area(pieces):
    length = F(0)
    right = F(-1)
    for a,b in sorted(pieces):
        assert -1<=a<=b<=1
        length += max(0,b-max(a,right))
        right = max(right,b)
    return length/2

bands=list(zip(angles,angles[1:]))
out={(i,j):box(bands[i],bands[j]) for i,j in
     combinations_with_replacement(range(len(bands)),2)}
nontrivial=sharp=0
for mask in range(1<<len(bands)):
    I=[i for i in range(len(bands)) if mask>>i&1]
    a=sum(((bands[i][0][0]-bands[i][1][0])/2 for i in I),F(0))
    b=area(out[ij] for ij in combinations_with_replacement(I,2))
    assert b>=4*a*(1-a)
    if 0<a<F(1,2):
        nontrivial+=1
        if b==4*a*(1-a):
            sharp+=1
            assert I==list(range(len(I))) or I==list(range(12-len(I),12))
    if a>=F(1,2):
        assert b==1
print('112 masks, positive area below one half, tight among those',
      1<<len(bands),nontrivial,sharp)
