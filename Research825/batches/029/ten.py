"""ID 194. Integer shadow certificate, rank budgets, and parent cuts."""
from itertools import combinations, combinations_with_replacement, permutations
from math import comb

def K(i,j):
    return sum((-1)**s*3**(i-s)*comb(j,s)*comb(8-j,i-s) for s in range(i+1))

for j in range(9):
    c=3*K(1,j)+K(2,j)+(-1)**j*(4*K(0,j)+2*K(1,j))
    if j==0 or j>=5:
        assert c==(376 if j==0 else -8)
A=[1,0,0,0,0,12,20,12,3]
assert all(sum(e**j*K(i,j)*a for j,a in enumerate(A))>=0
           for i in range(9) for e in [1,-1])
print('194 enumerator bound and relaxation point',sum(A))
def cost(r):
    return 37 if r==1 else 43 if r in (2,4,8,16) else 53
options=[h for h in combinations_with_replacement(range(1,8),6)
         if sum(h)==16 and sum(r*r for r in h)<=48]
assert min(sum(map(cost,h)) for h in options)>256
print('194 feasible rank lists before sphere test', options)
G=[[int(x) for x in row] for row in [
    "01001314","10001142","00034011","00300213",
    "11400100","31021032","14110303","42130230"]]
assert all(G[i][i]==0 and all(G[i][j]==G[j][i] for j in range(8)) for i in range(8))
def sign(p):
    return (-1)**sum(x>y for x,y in combinations(p,2))
from math import prod
dets=[]
for S in combinations(range(8),4):
    T=sorted(set(range(8))-set(S))
    dets.append(sum(sign(p)*prod(G[i][j] for i,j in zip(S,p)) for p in permutations(T))%5)
assert all(dets)
print("194 quinary cut determinant histogram", [dets.count(i) for i in range(5)])
