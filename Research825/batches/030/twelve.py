"""ID 199. Exact purity certificate and a search over ternary circulant graphs."""
from math import comb
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter

dual=[2*sum((-1)**(i+1)*F(comb(12-j,i-j),3**i) for i in range(j,6))
      for j in range(6)]
assert dual[0]==F(52,27) and min(dual)>0
excess=3**6*dual[0]-comb(12,6)
assert excess==480
print("199 purity coefficients",list(map(str,dual)))
print("199 mean normalized excess at least",excess/comb(12,6)/64**2)
# For a commuting character sum of 64 cube roots of unity.
counts=Counter(a*a+b*b+c*c-a*b-b*c-a*c
               for a in range(65) for b in range(65-a) for c in [64-a-b])
assert min(counts)==1
print("199 triples and minimum squared norm",sum(counts.values()),min(counts))

# Categorize unordered balanced cuts into cyclic orbits via their binary mask.
full=(1<<12)-1
def canon(mask):
    return min((m>>i)|((m<<(12-i))&full)
               for i in range(12) for m in (mask,mask^full))
orbits=Counter(canon(1+sum(1<<j for j in js))
               for js in combinations(range(1,12),5))
assert sum(orbits.values())==462
cuts=[([i for i in range(12) if m>>i&1],
       [i for i in range(12) if not m>>i&1],size) for m,size in orbits.items()]

def rank3(rows):
    pivots={}
    for row in rows:
        for i in range(6):
            if row[i]==0:
                continue
            if i not in pivots:
                pivots[i]=[(a*row[i])%3 for a in row]
                break
            row=[(a-row[i]*b)%3 for a,b in zip(row,pivots[i])]
    return len(pivots)

def histogram(g):
    M=[[g[min((i-j)%12,(j-i)%12)] for j in range(12)]for i in range(12)]
    hist=Counter()
    for L,R,size in cuts:
        hist[6-rank3([[M[i][j] for j in R] for i in L])]+=size
    return hist

table=[]
for c in product(range(3),repeat=6):
    hist=histogram((0,)+c)
    E=2*sum((3**h-1)*num for h,num in hist.items())
    assert E>=excess
    table.append((E,462-hist[0],c,sorted(hist.items())))
print("199 cut orbits, graphs",len(orbits),len(table))
print("199 minimum excess, failures, distances 1..6, nullities",min(table))
print("199 fewest failed cuts",min(table,key=lambda t:(t[1],t[0])))
print("199 graphs attaining purity bound",sum(t[0]==excess for t in table))
