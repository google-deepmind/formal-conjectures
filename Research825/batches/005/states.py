"""ID 028. Enumerate abelian transitive multiplier actions on up to five states."""
from itertools import product

N = 448
exponents = {}
for n in range(1, N + 1):
    m = n
    powers = []
    for p in (2, 3, 5, 7):
        a = 0
        while m % p == 0:
            m //= p
            a += 1
        powers.append(a)
    if m == 1:
        exponents[n] = powers
triples = sorted(((x, y, (x + 14*y)//2)
                  for x in exponents if x % 2 == 0 for y in exponents
                  if (x + 14*y)//2 in exponents), key=lambda t: (max(t), t))
print("7-smooth numbers", len(exponents), "ordered triples", len(triples))
assert len(exponents) == 99 and len(triples) == 586
total = 0
for group, q, bound in [('C1',1,8), ('C2',2,9), ('C3',3,98), ('C4',4,112),
                         ('C5',5,448), ('C2xC2',4,9)]:
    worst = 0
    for w in product(range(q), repeat=4):
        total += 1
        if group == 'C2xC2':
            def label(v):
                a, b, c, d = (i if j % 2 else 0 for i, j in zip(w, v))
                return a ^ b ^ c ^ d
        else:
            def label(v):
                return sum(i*j for i, j in zip(w, v)) % q
        colours = {n: label(v) for n, v in exponents.items()}
        first = next(t for t in triples if len({colours[n] for n in t}) == 1)
        if max(first) > worst:
            worst, weights, witness = max(first), w, first
    print(group, "assignments", q**4, "threshold", worst, "weights", weights, "witness", witness)
    assert worst == bound
assert total == 1235
