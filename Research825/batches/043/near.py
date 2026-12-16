"""ID 268. Reduced Latin squares, isotopy orbits, and connected duplex counts."""
from itertools import permutations, combinations
from collections import Counter

R = tuple(range(6))
pairs = tuple(combinations(R,2))
perms = tuple(permutations(R))

def reduced(L=(R,)):
    r = len(L)
    if r == 6:
        yield L
        return
    used = list(map(set,zip(*L)))
    for row in first[r]:
        if all(a not in b for a,b in zip(row,used)):
            yield from reduced(L+(row,))

def orbit(L):
    # Choose the old first row, reorder columns, normalize symbols and sort rows.
    for old in L:
        for cols in perms:
            f = {old[j]:i for i,j in enumerate(cols)}
            yield tuple(sorted(tuple(f[row[j]] for j in cols) for row in L))

def connected(mask,L):
    # Contract each of the six row edges. Join rows sharing a column or symbol.
    lines = []
    for r in R:
        columns = (mask>>(6*r)) & 63
        lines.append(columns | sum(1<<(6+L[r][c]) for c in R if columns>>c&1))
    seen = lines[0]
    for _ in range(5):
        for v in lines:
            if v & seen:
                seen |= v
    return seen == 4095

def robust(mask,L):
    points = [(r,c,L[r][c]) for r in R for c in R if mask>>(6*r+c)&1]
    adj = [sum(1<<j for j,q in enumerate(points)
               if i!=j and (p[0]==q[0] or p[1]==q[1] or p[2]==q[2]))
           for i,p in enumerate(points)]
    for i,j in combinations(range(12),2):
        remaining = 4095 ^ (1<<i) ^ (1<<j)
        queue = remaining & -remaining
        while queue:
            b = queue & -queue
            remaining ^= b
            queue = (queue | adj[b.bit_length()-1]) & remaining
        if remaining:
            return False
    return True

def plexes(L):
    # Per row choose two columns. 'once' and 'twice' are 12-bit occupancy masks.
    options = [[((1<<i | 1<<j) << (6*r), (1<<i | 1<<j | 64<<row[i] | 64<<row[j]))
                for i,j in pairs] for r,row in enumerate(L)]
    def walk(r,mask,once,twice):
        if r == 6:
            assert twice == 4095
            yield mask
            return
        for bit,used in options[r]:
            if not used & twice:
                yield from walk(r+1, mask|bit,once|used,twice|(once&used))
    return set(walk(0,0,0,0))

def near_counts(L):
    # Choose the unique sparse row first. Remaining rows have two cells each.
    options = [[((1<<i | 1<<j) << (6*r), (1<<i | 1<<j | 64<<row[i] | 64<<row[j]))
                for i,j in pairs] for r,row in enumerate(L)]
    def walk(r,once,twice,components):
        if r == 6:
            assert once == 4095 and twice.bit_count()==10
            return int(len(components)==1)
        if r == sparse:
            return walk(r+1,once,twice,components)
        total = 0
        for bit,used in options[r]:
            if used & twice:
                continue
            merged = used
            new = []
            for part in components:
                if used & part:
                    merged |= part
                else:
                    new.append(part)
            new.append(merged)
            total += walk(r+1,once|used,twice|(once&used),new)
        return total
    total = 0
    for sparse in R:
        for j in R:
            used = (1<<j) | (64<<L[sparse][j])
            total += walk(0,used,0,[used])
    return total

def audit():
    global first
    first = [[p for p in perms if p[0]==r] for r in R]
    pool = set(reduced())
    assert len(pool) == 9408
    hist = Counter()
    reps = 0
    nearhist = Counter()
    while pool:
        L = min(pool)
        group = set(orbit(L))
        assert L in group and group <= pool
        pool -= group
        all_masks = plexes(L)
        C = {m for m in all_masks if connected(m,L)}
        full = (1<<36)-1
        cache = {}
        def good(k):
            if k not in cache:
                cache[k] = robust(k,L)
            return cache[k]
        part = any((full ^ a ^ b) in C and good(a) and good(b) and good(full^a^b)
                   for a in C if a&1 for b in C if not a&b)
        hist[len(C)] += len(group)
        assert part
        n = near_counts(L)
        nearhist[n] += len(group)
        reps += 1
        print("268 orbit, duplexes, connected, 3-connected partition, near supports",len(group),len(all_masks),len(C),part,n)
    assert reps == 22 and min(nearhist) == 18432 and min(hist)==220
    print("268 near histogram",sorted(nearhist.items()))
    print("268 reps / histogram",reps,sorted(hist.items()))

if __name__ == "__main__":
    audit()
