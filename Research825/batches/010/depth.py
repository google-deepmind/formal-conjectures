from itertools import permutations
from math import gcd
from functools import lru_cache
def opts(R,l):
 for u,b in permutations(R,2):
  D={}
  for t in R:
   if t==u or t==b:continue
   for s in R:
    if s==u:continue
    a=t-u
    z=(t-b)*(s-u)
    g=gcd(a,z)*(1 if z>0 else -1)
    D.setdefault((a//g,z//g),{})[t]=s
  for w,d in D.items():
   if len(d)>=l+1:yield u,b,w,d
@lru_cache(None)
def path(R,l):
 if l==0:return [] if len(R)>=2 else None
 for u,b,w,d in opts(R,l):
  p=path(tuple(sorted(d)),l-1)
  if p!=None:return [(u,b,w,d)]+p
# The predicate is monotone in the ambient set. Test the final failing length.
assert __debug__
for depth,k in [(1,5),(2,10),(3,25)]:
 assert path(tuple(range(k-1)),depth) is None
 assert path(tuple(range(k)),depth) is not None
 print('053 refinement depth, first length for two-observation base',depth,k)
