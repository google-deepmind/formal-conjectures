"""ID 447. A cyclic order-12 example and exact necessary conditions at 3452."""
from math import isqrt
from itertools import combinations_with_replacement, product
from collections import Counter

def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))
def neg(row):
    return [-t for t in row]
def williamson(A,B,C,D):
    blocks=[[A,B,C,D],[neg(B),A,neg(D),C],
            [neg(C),D,A,neg(B)],[neg(D),neg(C),B,A]]
    n=len(A)
    return [[s[(j-i)%n] for s in row for j in range(n)]
            for row in blocks for i in range(n)]
def verify(H):
    n=len(H)
    assert all(len(r)==n and set(r)<={1,-1} for r in H)
    assert all(sum(a*b for a,b in zip(u,v))==n*(i==j)
               for i,u in enumerate(H) for j,v in enumerate(H))
verify([])
B=[1,-1,-1]
H=williamson([1,1,1],B,B,B)
verify(H)
assert all(H[(i//3)*3+(i+1)%3][(j//3)*3+(j+1)%3]==H[i][j]
           for i in range(12) for j in range(12))
print("447 empty and cyclic 12 controls passed")

p,q=863,431
n=4*p
assert prime(p) and prime(q) and p==2*q+1
assert (n-2)%3==0 and (n-2)%9!=0
profiles=[v for v in combinations_with_replacement(range(1,isqrt(n)+1,2),4)
          if sum(s*s for s in v)==n]
assert len(profiles)==42 and max(v.count(1) for v in profiles)==1
S={pow(2,i,p) for i in range(q)}
assert len(S)==q and pow(2,q,p)==1
assert {a for a in range(1,p) if pow(a,q,p)==1}==S
orbits=[{0},S,set(range(1,p))-S]
assert all({(2*x)%p for x in O}==O for O in orbits)
sums=Counter(abs(sum(t*len(O) for O,t in zip(orbits,v)))
             for v in product([-1,1],repeat=3))
assert set(sums)=={1,p-2,p}
print("447 multiplier orbits",list(map(len,orbits)),"absolute sums",sorted(sums.items()))
print("447 unordered profiles",len(profiles),"including a unit",
      [v for v in profiles if v[0]==1])
for a,b,c,d in profiles:
    R=[[a,b,c,d],[-b,a,-d,c],[-c,d,a,-b],[-d,-c,b,a]]
    assert all(sum(x*y for x,y in zip(u,v))==n*(i==j)
               for i,u in enumerate(R) for j,v in enumerate(R))
print("447 scalar quaternion completions",len(profiles))
