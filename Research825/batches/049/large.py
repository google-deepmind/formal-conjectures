"""ID 298. Finite tests of the two rank conditions on abstract closure systems."""
from itertools import permutations, product, combinations

# Finite topologies cannot model the infinite Hausdorff compactum.
# We isolate the closure quantifier with labelled posets instead.
def posets(n):
    seen=set()
    pairs=list(combinations(range(n),2))
    for p in permutations(range(n)):
        for mask in range(1<<len(pairs)):
            row=[1<<i for i in range(n)]
            for k,(i,j) in enumerate(pairs):
                if mask>>k&1:
                    row[p[i]] |= 1<<p[j]
            if all(not (a>>i&1) or not (row[i]&~a)
                   for a in row for i in range(n)):
                seen.add(tuple(row))
    return seen

n=4
sets=range(1<<n)
hist=[0]*4
strict=0
for cones in posets(n):
    closed=[s for s in sets if all(not(s>>i&1) or not (c&~s)
                                     for i,c in enumerate(cones))]
    for base in sets: # subsets of base form the toy bounded ideal
        for C in sets:
            exc=[s for s in closed if not s&~C and s&~base]
            # Every closed set inside C is bounded iff every point in C
            # outside base has some specialization outside C.
            test=all(not(C>>i&1) or (base>>i&1) or bool(c&~C)
                     for i,c in enumerate(cones))
            assert test==(not exc)
            if test and C&~base:
                strict+=1
    for grade in product(range(3),repeat=n):
        C=[sum(1<<i for i,g in enumerate(grade) if g<=j) for j in range(2)]
        for base in sets:
            covers=not(base&~C[1])
            sound=all((s&~C[1]) or not(s&~base) for s in closed)
            hist[2*int(covers)+int(sound)]+=1
print('298 posets, subset tests, strict cases',len(posets(n)),len(posets(n))*256,strict)
print('298 truncated covers neither, sound only, coverage only, both',hist)
