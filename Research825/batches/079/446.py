"""Exact clique, coloring and induced star tests in the Mycielski graph of C5."""
from functools import lru_cache
n=11
allv=(1<<n)-1
N=[0]*n
def edge(i,j):
    N[i]|=1<<j
    N[j]|=1<<i
for i in range(5):
    edge(i,(i+1)%5)
    edge(i+5,(i+1)%5)
    edge(i+5,(i-1)%5)
    edge(10,i+5)
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
@lru_cache(None)
def indep(s):
    if not s:return True
    b=s&-s
    return not (N[b.bit_length()-1]&s) and indep(s^b)
@lru_cache(None)
def clique(s):
    if not s:return 0
    b=s&-s
    return max(clique(s^b),1+clique(s&N[b.bit_length()-1]))
@lru_cache(None)
def chrom(s):
    if not s:return 0
    b=s&-s
    t=(s^b)&~N[b.bit_length()-1]
    result=s.bit_count()
    y=t
    while True:
        if indep(y): result=min(result,1+chrom(s^b^y))
        if not y:return result
        y=(y-1)&t
    return result
for s in range(allv+1):
    w,c=clique(s),chrom(s)
    assert w<=2 and w<=c
    d=max(((N[i]&s).bit_count() for i in bits(s)),default=0)
    assert d<=5 and c<=d+1 and all(indep(N[i]&s) for i in bits(s))
    if s!=allv:assert c<=3
assert (clique(allv),chrom(allv))==(2,4)
print("446 induced subgraphs",allv+1,"full clique and chromatic numbers",clique(allv),chrom(allv))
# Subdivide one edge of K_{1,5}. The center of degree five must be vertex 10.
# Any extension leaf has to be nonadjacent to four of the five neighbors.
for i in range(n):
    if N[i].bit_count()<5:continue
    for j in bits(allv&~N[i]&~(1<<i)):
        assert (N[j]&N[i]).bit_count()!=1
print("446 no induced K1,6 or one-arm subdivision of K1,5")
