from bisect import bisect_left
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
from math import floor,ceil
from fractions import Fraction as F
from runpy import run_path
H=30
scale=10**90
weights=[scale]
error=0
for i,(l,u,q) in enumerate([('lo','hi','D'),('a','b','S'),('s','t','Q'),('s','t','Q'),('lo','hi',None)],465):
    with redirect_stdout(StringIO()):
        v=run_path(f'{i}.py')
    d=v[q] if q else 1
    a,b=floor(F(scale*v[l],d)),ceil(F(scale*v[u],d))
    assert 0<=b-a<=2
    weights.append(a)
    error+=H*(b-a)
def sums(w):
    a,b,c=w
    return sorted(a*i+b*j+c*k for i,j,k in product(range(-H,H+1),repeat=3))
A,B=sums(weights[:3]),sums(weights[3:])
assert A.count(0)==B.count(0)==1
best=min(abs(x+B[k]) for x in A for j in [bisect_left(B,-x)] for k in (j-1,j,j+1)
         if 0<=k<len(B) and (x or B[k]))
assert best>error
print('nonzero vectors',61**6-1,'certified lower bound',(best-error),'/',scale)
