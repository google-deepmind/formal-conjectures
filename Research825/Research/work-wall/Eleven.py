"""Recheck graph6 certificates from FC pulls 10203 and 10437 in plain Python."""
from itertools import combinations
from collections import Counter

def decode(s):
    n = ord(s[0])-63
    assert 0 < n < 63
    bits = ''.join(format(ord(x)-63, '06b') for x in s[1:])
    assert len(bits) == (n*(n-1)//2+5)//6*6 and '1' not in bits[n*(n-1)//2:]
    g = [set() for _ in range(n)]
    for bit,(i,j) in zip(bits, ((i,j) for j in range(n) for i in range(j))):
        if bit == '1':
            g[i].add(j)
            g[j].add(i)
    reached = {0}
    for _ in range(n):
        reached |= set.union(*(g[i] for i in reached))
    assert len(reached) == n
    return g

def parts(V):
    for k in range(len(V)+1):
        for v in combinations(V,k):
            yield set(v)

def star(g, v):
    return max(len(S) for S in parts(g[v]) if all(not (S & g[i]) for i in S))

def test(row,code):
    g = decode(code)
    n = len(g)
    V = set(range(n))
    seq = sorted(map(len,g))
    ds = [D for D in parts(V) if all(len(g[i] & D) >= 2 for i in V-D)]
    best = min(ds,key=len)
    d = len(best)
    print(row,code,'degrees',seq,'edges',sum(seq)//2,'minimum',d,'example',sorted(best))
    if row==685:
        mult = max(Counter(seq).values())
        q = seq[max(1,n//4)-1]
        low = sum(x<=2 for x in seq)
        assert (n,mult,q,low,d) == (11,2,1,2,6)
        assert d > mult*(q+low)-1
    else:
        vals = [star(g,v) for v in range(n)]
        m = vals.count(min(vals))
        wp = max([0]+[k for k,x in enumerate(seq,1) if k+x<=n])
        print('local independence',vals,'m',m,'wp',wp)
        assert (n,wp,m,d)==(11,4,1,5)
        assert 3*d > 2*wp + 6*m

if __name__ == '__main__':
    assert __debug__
    test(685,'J??FFfwt{__')
    test(690,'JoZfnjtrwC?')
