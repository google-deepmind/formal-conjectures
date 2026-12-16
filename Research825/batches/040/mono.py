"""ID 250. Exhaustive finite tests of prefix-chain, trace, and tail lemmas."""
N = 4
X = range(1 << N)
nodes = range(1,1 << N)

def prefix(s,a):
    return a & ((1 << s.bit_length())-1) == s

def code(a):
    return sum(1 << (s-1) for s in nodes if prefix(s,a))

def run():
    ancestors = {s:code(s) for s in nodes}
    legal = set()
    for word in range(1 << len(nodes)):
        turned_on = [s for s in nodes if word >> (s-1) & 1]
        if any(ancestors[s] & word != ancestors[s] for s in turned_on):
            continue
        if any(not (prefix(s,t) or prefix(t,s))
               for s in turned_on for t in turned_on):
            continue
        union = 0
        for s in turned_on:
            union |= s
        assert code(union) == word
        legal.add(word)
    assert legal == set(map(code,X)) and len(legal) == len(X)
    print("250 cube words, legal codes", 1 << len(nodes), len(legal))
    cones = [sum(1 << a for a in X if prefix(s,a)) for s in nodes]
    for D in range(1 << len(X)):
        traces = {D & C for C in cones}
        for d in X:
            if D >> d & 1:
                chain = sorted((t for t in traces if t >> d & 1),
                               key=int.bit_count, reverse=True)
                assert all(u & v == v and u != v for u,v in zip(chain, chain[1:]))
                assert len(chain) <= D.bit_count()
        assert len(traces) <= 1 + D.bit_count()**2
    print("250 subsets checked for traces", 1 << len(X))
    flips = 0
    for a in X:
        for j in range(N):
            b = a ^ (1 << j)
            assert a != b and code(a) != code(b)
            assert all(prefix(s,a)==prefix(s,b) for s in nodes if s.bit_length() <= j)
            flips += 1
    print("250 bounded-prefix flips", flips)

if __name__ == "__main__":
    run()
