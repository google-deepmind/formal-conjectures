"""ID 120. Mixed Haar moments as exact coefficients of Laurent polynomials."""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product


def coef(m, k, d):
    # Coefficient at (1,...,1,0,...,0), k ones, in (sum cos)^d.
    c=[1]+[0]*d
    for i in range(m):
        r=int(i<k)
        c=[sum(comb(j,t)*comb(t,(t+r)//2)*c[j-t]
               for t in range(r,j+1,2)) for j in range(d+1)]
    return Q(c[d],2**d)

for k in range(1,7):
    for m in (8,32,128):
        assert coef(m,k,k)==Q(factorial(k),2**k)
        assert coef(m,k,k-1)==coef(m,k,k+1)==0
        lead=comb(m,k)*coef(m,k,k)/m**k
        tail=comb(m,k)*coef(m,k,k+2)/m**(k+2)
        assert tail==lead*Q((k+2)*(k+1)*(2*m-k),8*m*m)
    print("120 k, leading and next mixed moments at m=128",k,lead,tail)

# Independent enumeration for 3 variables.
for d in range(6):
    for k in range(4):
        goal=[1]*k+[0]*(3-k)
        hits=0
        for word in product((1,-1,2,-2,3,-3), repeat=d):
            hits+=([word.count(i)-word.count(-i) for i in range(1,4)]==goal)
        assert Q(hits,2**d)==coef(3,k,d)
print("120 all 24 enumeration checks passed")
