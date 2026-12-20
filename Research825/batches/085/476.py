"""ID 476. Exact meet-in-the-middle search and independent recurrence checks."""
from collections import defaultdict


def append(d,m):
    w = list(d)
    for _ in range(m):
        w = w[1:]+[sum(w)]
    return w[-1]


def sums(weights):
    vals = [0]
    for w in weights:
        vals = [s + v*w for s in vals for v in range(10)]
    return vals


def run(k):
    G = [0]*(k+1)
    hits = []
    m = bound = 0
    lim = 10**k
    while G[-1] < 3*lim:
        G.append(1+sum(G[-k:]))
        m += 1
        g = G[-1]
        assert m==1 or 3*G[-2] <= 2*g <= 4*G[-2]
        W = [g-G[-1-i] for i in range(1,k+1)]
        for i in range(k):
            d = [int(i==j) for j in range(k)]
            assert W[i]==append(d,m)
        if 9*k*g < lim//10 or g >= 3*lim:
            continue
        h = 1
        while 10**(k-h)>g:
            h += 1
        bound += 2**h * 5**k
        coeff = [10**(k-1-i)-w for i,w in enumerate(W)]
        cut = k//2
        left = defaultdict(list)
        for a,val in enumerate(sums(coeff[:cut])):
            if a >= 10**(cut-1):
                left[val].append(a)
        keys = set()
        for b,val in enumerate(sums(coeff[cut:])):
            for a in left.get(-val,()):
                x = a*10**(k-cut)+b
                d = list(map(int,str(x)))
                assert len(d)==k and append(d,m)==x
                key = tuple(d[:h])+tuple(t//2 for t in d[h:])
                assert key not in keys
                keys.add(key)
                hits.append(x)
    assert len(set(hits)) == len(hits) <= bound
    return sorted(hits)


def direct(x):
    w = list(map(int,str(x)))
    while w[-1]<x:
        w=w[1:]+[sum(w)]
    return w[-1]==x


for k in range(2,11):
    found=run(k)
    if k<=5:
        assert found==[x for x in range(10**(k-1),10**k) if direct(x)]
    print("476",k,len(found),found)
