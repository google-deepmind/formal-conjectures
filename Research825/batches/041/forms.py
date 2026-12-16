"""ID 256. Exhaustive parity test over C((t1))...((t_r)). Python 3.10+."""
from collections import Counter

def even_words(diag):
    # dynamic count of Clifford basis monomials by length parity and value mod 2
    table = Counter({(0,0): 1})
    for a in diag:
        table += Counter({(p^1,v^a):n for (p,v),n in table.items()})
    return {v:n for (p,v),n in table.items() if not p}

def run(d):
    r = d - 1
    delta = (1<<r) - 1
    A = [0] + [1<<i for i in range(r)]
    T = A + [delta]
    q, t = even_words(A), even_words(T)
    assert len(q) == len(t) == 1<<r
    assert set(q.values()) == {1} and set(t.values()) == {2}
    # over adjoining sqrt(product t_i), old monomial classes merge in pairs
    reduce_class = lambda v: min(v,v^delta)
    merged = Counter(reduce_class(v) for v in q)
    assert len(merged)==1<<(r-1) and set(merged.values())=={2}
    assert len({reduce_class(a) for a in A})==d
    assert len({reduce_class(a) for a in T})==d
    # every monomial completion of the seed over the original Laurent field
    profile = Counter((a not in A, a^delta==0) for a in range(1<<r))
    assert profile == {(False,False):d,(True,True):1,(True,False):(1<<r)-d-1}
    print(d, len(q), len(merged), profile[True,False])

for d in (9,11,13,15,17):
    run(d)
