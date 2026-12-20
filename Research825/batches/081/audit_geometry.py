"""Cross-check the local square criterion by eliminating the four free coordinates."""
from itertools import product
from fractions import Fraction as Q

def constraints(z,x):
    A,B,C,D=z
    a,b,c,d=x
    # q+s=p+r and q-s=clockwise(p-r) with base square subtracted
    return (B+d-A-C, b+D-a-c, B-d-a+c, b-D+A-C)

def solve(z):
    zero=(0,)*4
    b=constraints(z,zero)
    cols=[constraints(zero,tuple(int(i==j) for j in range(4))) for i in range(4)]
    M=[list(map(Q,row))+[Q(-v)] for row,v in zip(zip(*cols),b)]
    for i in range(4):
        k=next(k for k in range(i,4) if M[k][i])
        M[i],M[k]=M[k],M[i]
        M[i]=[x/M[i][i] for x in M[i]]
        for k in range(4):
            if k!=i:
                M[k]=[x-M[k][i]*y for x,y in zip(M[k],M[i])]
    return tuple(r[-1] for r in M)
sol=[]
for z in product((-1,1), repeat=4):
    x=solve(z)
    assert constraints(z,x)==(0,)*4
    A,B,C,D=z
    assert x==(-A+B+D,-A+C+D,-B+C+D,A-B+C)
    sol.append(x)
assert all(max(map(abs,col))==3 for col in zip(*sol))
print("458: independent elimination on all 16 corners, each maximum is 3")
