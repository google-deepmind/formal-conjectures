"""Independent exact checks for 023–025, without numerical optimization."""
from itertools import product
from pathlib import Path
from collections import Counter
import re
if not __debug__:
    raise RuntimeError('Assertions required')

def add(x, d, k=1):
    return tuple((a+k*b)%3 for a,b in zip(x,d))

def space(n):
    return list(product(range(3), repeat=n))

def directions(n):
    return list(product(range(2), repeat=n))

# Verify the Lean certificate in ordinary tuple coordinates.
V = [v for v in space(6) if sum(v)%3 == 0]
src = Path(__file__).with_name('OddLines.lean').read_text()
edges = [tuple(map(int,t)) for t in re.findall(r'\((\d+), (\d+), (\d+)\)',src)]
assert len(edges)==25
counts = Counter()
for a,b,c in edges:
    d = add(V[b],V[a],-1)
    assert set(d)=={0,1} and sum(d)==3 and add(V[b],d)==V[c]
    counts.update([a,b,c])
assert [i for i in counts if counts[i]%2]==[0]
print('Parity certificate', len(edges), 'lines, multiplicities', sorted(Counter(counts.values()).items()))

# Distribution of hits, including d=0. Test all sets through dimension two.
def check(n, sets):
    X = space(n)
    lines = [(x, add(x,d), add(x,d,2)) for x in X for d in directions(n)]
    for A in sets:
        hits = Counter(sum(x in A for x in l) for l in lines)
        m = len(A)
        pairs = sum(x in A and y in A for x,y,z in lines)
        assert 25*(hits[1]+hits[3]) >= m*2**n
        assert hits[1] == 3*m*2**n - 6*pairs + 3*hits[3]
        assert 8*pairs*3**n >= (9*m*m-m*3**n)*2**n
        assert 400*hits[3]*3**n >= m*(675*m-371*3**n)*2**n
        nonzero = hits[3]-m
        assert nonzero >= 0 and nonzero%3 == 0
    print('Density checks', n, len(sets))

for n in range(3):
    X = space(n)
    check(n, [{x for i,x in enumerate(X) if mask>>i&1} for mask in range(1<<len(X))])
# Include all 27 translates of a dimension-three maximizer and their complements.
X = space(3)
base = {x for i,x in enumerate(X) if (7257413>>i)&1}
assert len(base)==14 and all(add(x,d) not in base or add(x,d,2) not in base
                             for x in base for d in directions(3) if any(d))
translates = [{add(x,t) for x in base} for t in X]
check(3, translates+[set(X)-A for A in translates])

# Two opposite paraboloids and two extra points in the third layer.
cap = {(x,y,(s*(x*x+y*y))%3,z)
       for x,y in space(2) for z,s in [(0,1),(1,-1)]} | {(0,0,1,2),(0,0,2,2)}
assert len(cap)==20
assert all(add(x,y,-1) != (0,)*4 and tuple((-u-v)%3 for u,v in zip(x,y)) not in cap
           for x in cap for y in cap if x!=y)
lift = {x+y for x in space(4) for y in space(4) if add(x,y) in cap}
assert len(lift)==1620
assert all(add(x,d) not in lift or add(x,d,2) not in lift
           for d in directions(8) if any(d) for x in lift)
print('Cap',len(cap),'lift',len(lift),'nonzero directed tests',len(lift)*255)
