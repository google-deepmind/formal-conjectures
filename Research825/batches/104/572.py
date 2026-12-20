"""Binary vector matroid on labelled occurrences. Integers encode bit vectors."""
from itertools import permutations

def rank(xs):
    span = {0}
    for x in xs:
        span |= {x ^ y for y in span}
    return len(span).bit_length() - 1

def ranks(rows):
    return [rank(c) for c in zip(*rows)]

for n in range(3, 11):
    v = [1 << i for i in range(n)]
    base = v[1:]
    rows = [[1] + base[i:] + base[:i] for i in range(n-1)]
    rows.append([1] + [1 ^ x for x in base])
    assert ranks(rows) == [1] + [n]*(n-1)
    assert all(rank(r)==n for r in rows)
    goal = [v[i:]+v[:i] for i in range(n)]
    goal[-1] = [1 if x==1 else 1^x for x in goal[-1]]
    assert all(sorted(a)==sorted(b) for a,b in zip(rows,goal))
    assert ranks(goal) == [n]*n and sum(a!=b for a,b in zip(rows,goal))==n-1
print('572 sharp changed-row family checked n=3..10')

a = [(1,2,4,8),(9,11,12,10),(14,3,9,11),(11,3,2,15)]
assert all(rank(r)==4 for r in a) and ranks(a)==[4,3,4,4]
assert sum(ranks(a[:i]+[p]+a[i+1:])==[4]*4
           for i in range(4) for p in permutations(a[i]))==0
b = [a[0],(9,11,10,12),a[2],(3,15,11,2)]
assert all(sorted(x)==sorted(y) for x,y in zip(a,b))
assert ranks(b)==[4]*4
print('572 rank four, one rank unit lost, 0 of 96 one-row attempts, two rows suffice')
