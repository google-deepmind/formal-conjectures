"""Finite two-copy swap obstruction. All arithmetic is rational."""
from fractions import Fraction as F
from math import comb
from itertools import product


def audit(n,r):
    k=n//2
    coeff=[sum((-1)**i*comb(r,i)*comb(n-r,j-i)
               for i in range(min(r,j)+1)) for j in range(n+1)]
    direct=[0]*(n+1)
    for bits in product(range(2),repeat=n):
        direct[sum(bits)]+=(-1)**sum(bits[:r])
    assert direct==coeff==coeff[::-1]
    test=sum(F(c,2**min(j,n-j)) for j,c in enumerate(coeff))
    assert test<0
    # Average the location of the r minus signs. Retain the positive coefficients only.
    budget=sum(max(0,coeff[j])*(1 if 2*j==n else 2) for j in range(n-k,n+1))
    print('swap',n,r,coeff,'test',test,'budget',budget,'mass floor',-test/budget)
    return -test/budget


for n,r in [(8,8),(10,8),(12,8),(12,12)]:
    audit(n,r)

# Graph search over the field of five elements, circulant and symmetric.
from itertools import combinations
def det(rows):
    sign=1
    for i in range(len(rows)):
        j=next((j for j in range(i,len(rows)) if rows[j][i]%5),None)
        if j is None:
            return 0
        if j!=i:
            rows[i],rows[j]=rows[j],rows[i]
            sign*=-1
        z=rows[i][i]%5
        sign=sign*z%5
        for j in range(i+1,len(rows)):
            q=rows[j][i]*pow(z,-1,5)%5
            rows[j]=[(x-q*y)%5 for x,y in zip(rows[j],rows[i])]
    return sign%5

def checks(row):
    for S in combinations(range(10),5):
        T=sorted(set(range(10))-set(S))
        yield det([[row[min(abs(i-j),10-abs(i-j))] for j in T] for i in S])

for tail in product(range(5),repeat=5):
    if all(checks((0,)+tail)):
        print('parent quinary distances and determinants',tail,
              [list(checks((0,)+tail)).count(i) for i in range(5)])
        break
else:
    print('no quinary circulant found')
