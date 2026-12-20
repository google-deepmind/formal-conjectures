"""ID 501. Residue test for a spread obstruction and finite grid search."""
from itertools import product,combinations
from collections import Counter,defaultdict

roots={t:[x for x in range(8) if x**3%8==t] for t in (0,1,3,5,7)}
weights=[0 if x%4==2 else 1 if x==4 else 2 for x in range(8)]
pairs=[(i,j) for i,j in combinations(range(9),2) if i//3!=j//3 and i%3!=j%3]
table=Counter()
for a,b,c,d,e in product(roots,repeat=5):
    grid=[(x+y-a)%8 for x in [a,d,e] for y in [a,b,c]]
    if not any(grid) or any(t not in roots for t in grid): continue
    for z in product(*(roots[t] for t in grid)):
        cost=min(weights[z[i]]+weights[z[j]] for i,j in pairs)
        u=[(z[i+1]+z[i+3]-z[i]-z[i+4])//2 for i in [0,1,3,4]]
        det=u[0]*u[3]-u[1]*u[2]
        assert det%2**min(2,cost)==0
        table[cost,det%4]+=1
print('501 primitive mod 8 roots by (weight, det/4 mod 4)',sorted(table.items()))
assert 0 in {k for k,d in table if d%2}
assert 5*11**6 < 36*243*16*64
assert 5*17**6 < 16*36*243*16*64

# Positive differences repeated at least three times can be grid offsets.
B=1000
cubes=[x**3 for x in range(1,B+1)]
count=Counter(y-x for x,y in combinations(cubes,2))
base=defaultdict(list)
for x,y in combinations(cubes,2):
    if count[y-x]>=3: base[x].append(y-x)
seen=defaultdict(list)
for x,diffs in base.items():
    for pair in combinations(diffs,2): seen[pair].append(x)
hits=0
for (a,b),starts in seen.items():
    for triple in combinations(starts,3):
        if len({x+t for x in triple for t in (0,a,b)})==9: hits+=1
assert not hits
print('501 bound',B,'triple differences',sum(v>=3 for v in count.values()),'offset pairs',len(seen),'hits',hits)
