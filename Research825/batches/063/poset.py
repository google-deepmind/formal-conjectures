"""ID 368. Exhaust all naturally labelled posets through six points."""
from collections import Counter
from itertools import combinations

def orders(n, ds=()):
    if len(ds) == n:
        yield ds
        return
    for new in range(1 << len(ds)):
        if all(not (new >> i & 1) or d & new == d for i,d in enumerate(ds)):
            yield from orders(n, ds+(new,))

def extensions(ds, left, prefix=()):
    if not left:
        yield prefix
    for i,d in enumerate(ds):
        if left >> i & 1 and not (d & left):
            yield from extensions(ds, left ^ (1 << i), prefix+(i,))

def inspect(ds):
    n = len(ds)
    full = (1 << n)-1
    exts = list(extensions(ds, full))
    if len(exts) == 1:
        return None
    fair = []
    robust = []
    cert = twins = False
    for x,y in combinations(range(n),2):
        if ds[y] >> x & 1:
            continue
        def good(a,b):
            return 3*min(a,b) >= a+b
        counts = Counter()
        for w in exts:
            e = tuple(i for i in w if i != x and i != y)
            counts[e, w.index(x) < w.index(y)] += 1
        a = sum(v for (_,k),v in counts.items() if k)
        if good(a,len(exts)-a):
            fair.append((x,y,a))
        exterior = {e for e,k in counts}
        strong = all(good(counts[e,True], counts[e,False]) for e in exterior)
        if strong:
            robust.append((x,y))
        if ds[x] == ds[y]:
            S,T = ({i for i,d in enumerate(ds) if d >> z & 1} for z in (x,y))
            D = ds[x]
            ends = [i for i in range(n) if D >> i & 1 and
                    not any(D >> j & 1 and ds[j] >> i & 1 for j in range(n))]
            def general(A,B):
                for i in A-B:
                    for c in ends or [None]:
                        I = 0 if c is None else sum(1 << j for j in range(n)
                            if ds[i] >> j & 1 and j != x and j != y and not (ds[j] >> c & 1))
                        if 3*(ds[i] & ~I).bit_count()+1 < 2*(n-I.bit_count()-1-len(B)):
                            return False
                return True
            same = general(S,T) and general(T,S)
            assert same == strong
            twins |= same
        if ds[x] == ds[y] == 0:
            SX, SY = ({i for i,d in enumerate(ds) if d >> z & 1} for z in (x,y))
            def passes(S,T):
                return all(3*ds[i].bit_count()+1 >= 2*(n-1-len(T)) for i in S-T)
            check = passes(SX,SY) and passes(SY,SX)
            assert check == strong
            cert |= check
            for e in exterior:
                i,j = (next((r for r,z in enumerate(e,1) if z in S), n-1)
                       for S in (SX,SY))
                assert counts[e,True]+counts[e,False] == i*j+min(i,j)
                assert counts[e,i>j] == min(i,j)*(min(i,j)+1)//2
    assert fair
    return cert, bool(robust), len(exts), fair, twins

for n in range(2,7):
    results = Counter()
    fail = None
    for ds in orders(n):
        info = inspect(ds)
        if info is not None:
            results['nonchain'] += 1
            results['minima'] += info[0]
            results['equal_downsets'] += info[-1]
            results['any_robust_pair'] += info[1]
            if not info[1] and fail is None:
                fail = ds, info
    print(n, dict(results), 'first failure of stronger claim', fail)
