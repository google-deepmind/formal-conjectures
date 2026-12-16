"""220. Exhaustive F2 tests of two necessary conditions, no Ext oracle."""
from itertools import product, combinations_with_replacement
from collections import Counter


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def algebra_tests():
    # k + V + S, dim V=3, V.V=S, S.(V+S)=0. Labeled multiplication tables.
    # A row mask records the six structure constants of a symmetric form.
    pairs = list(combinations_with_replacement(range(3), 2))
    def form(mask):
        rows = [0]*3
        for bit, (i,j) in enumerate(pairs):
            if mask >> bit & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        return rows
    forms = [form(i) for i in range(64)]
    assert sum(rank(m)==1 for m in forms) == 7
    tally = Counter()
    for f in (1, 2):
        for basis in product(range(1,64), repeat=f):
            if rank(basis)!=f:
                continue
            rows = sum((forms[i] for i in basis), [])
            pencil = list(basis)
            if f == 2:
                pencil.append(basis[0]^basis[1])
            linear_socle = 3-rank(rows)
            visible_rank_one = any(rank(forms[i])==1 for i in pencil)
            tally[f,linear_socle,visible_rank_one] += 1
        print("220 table counts, socle in degree one, rank-one detector", f,
              sorted((a,b,c) for (s,a,b),c in tally.items() if s==f))
    assert sum(tally.values()) == 63+63*62


def compose(A,B):
    # Rows of matrices are binary masks. Return rows for A.B.
    def row(x):
        r=0
        for j,y in enumerate(B):
            if x>>j & 1:
                r ^= y
        return r
    return tuple(map(row,A))


def chain_tests():
    # The pair (U1,U2) meets the first necessary surjectivity test exactly
    # when rank(U1 X U2, as a function of X) equals b0*b2.
    count = passed = 0
    for b0,b1,b2 in product(range(1,4),repeat=3):
        As=list(product(range(1<<b1),repeat=b0))
        Bs=list(product(range(1<<b2),repeat=b1))
        for A,B in product(As,Bs):
            if any(compose(A,B)):
                continue
            count += 1
            if rank(A)*rank(B) != b0*b2:
                continue
            images = []
            for i,j in product(range(b1),repeat=2):
                X = [0]*b1
                X[i]=1<<j
                Z=compose(compose(A,X),B)
                images.append(sum(x<<(b2*k) for k,x in enumerate(Z)))
            assert rank(images)==b0*b2
            # A second surjectivity test needs B surjective for any b3>0.
            assert rank(B) < b1
            passed += 1
    assert 0 < passed < count
    print("220 zero composites, passing first test, passing both",count,passed,0)


if __name__ == "__main__":
    algebra_tests()
    chain_tests()
