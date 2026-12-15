"""IDs 027 and 029. All calculations are finite and use integer arithmetic."""
from itertools import product
from math import isqrt

C = 25
row = tuple(b for a in (1, 4096*C, 256*C, 32*C) for b in (a, C-a))
sums = {sum(x*y for x,y in zip(row, m)) for m in product(range(5),repeat=8) if any(m)}
p = 876607
assert all(p % t for t in range(2, isqrt(p)+1))
assert len(sums)==51196 and 0 not in sums and all(s%p for s in sums)
assert all(any(s%t==0 for s in sums) for t in (2,3,5))
print('Toy row',5**8-1,len(sums),4*sum(map(abs,row)),p)

def avoid(n):
    edges = [(x-1,y-1,(x+2*y)//5-1) for x,y in product(range(1,n+1),repeat=2)
             if (x+2*y)%5==0]
    return sum(all(not(c[x]==c[y]==c[z]) for x,y,z in edges)
               for c in product(range(2),repeat=n))
assert (avoid(14),avoid(15))==(2,0)
for p in range(16,201):
    assert all(s%p for s in (1,2,-5,3,-4,-3,-2))
    assert all((x+2*y-5*z)%p==0 for x,y,z in product(range(1,16),repeat=3)
               if x+2*y==5*z)
print('Two colours first forced at 15. Reduction checked for all moduli 16..200.')
E = [set((x,y,z)) for x,y,z in product(range(1,7),repeat=3) if (x+2*y+3*z)%7==0]
allowed = [m for m in range(64) if not any(all(m>>(v-1)&1 for v in e) for e in E)]
assert len(E)==30 and len(allowed)==7 and max(map(int.bit_count,allowed))==1
print('F7, row (1,2,3):',len(E),'ordered solutions, minimum palette 6')
