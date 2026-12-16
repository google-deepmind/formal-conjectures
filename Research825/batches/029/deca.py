"""ID 195. Exact dual certificate and two finite tests of the rank-four ansatz."""
from math import comb
from itertools import product, permutations
from collections import Counter

def K(i,j):
    return sum((-1)**s*3**(i-s)*comb(j,s)*comb(10-j,i-s) for s in range(i+1))
def dual(j):
    return 72*K(1,j)+28*K(2,j)+6*K(3,j)+(-1)**j*(8*K(2,j)+3*K(3,j))
assert [dual(j) for j in (0,6,7,8,9,10)] == [180*255]+[-180]*5
# Dodecacode graph with adjacent vertices 0,1 traced out.
rows=[sum(1<<j for j in range(12) if min((i-j)%12,(j-i)%12) in (1,3,6))
      for i in range(12)]
A,logical,full=Counter(),Counter(),Counter()
for x in range(4096):
    z=0
    for i in range(12):
        if (x>>i)&1:
            z ^= rows[i]
    full[(x|z).bit_count()]+=1
    tag=(x%4,z%4)
    w=((x|z)>>2).bit_count()
    if tag==(0,0):
        A[w]+=1
    if w<=5:
        logical[tag]+=1
assert full=={0:1,6:396,8:1485,10:1980,12:234}
assert A=={0:1,6:90,8:135,10:30}
assert len(logical)==16
print("195 dual, retained enumerator, logical multiplicities",dual(0),sorted(A.items()),
      sorted(Counter(logical.values()).items()))
# After translation the three nonzero differences span dimension <= 3.
v=list(product(range(3),repeat=3))
hist=Counter()
for triple in permutations(v[1:],3):
    D=Counter(tuple((x-y)%3 for x,y in zip(a,b))
              for a,b in permutations((v[0],)+triple,2))
    hist[sum(n==1 for n in D.values())]+=1
assert min(hist)>0
print("195 ordered triples by number of unique directed differences",sorted(hist.items()))
