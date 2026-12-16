"""ID 210. Search for a closed transition sequence avoiding every successful triple."""
from collections import Counter

from itertools import combinations

def four(arcs):
    # After contracting each surviving path, reconnect endpoints of equal labels.
    for edges in combinations(arcs,4):
        labels = {}
        for j,(a,b) in enumerate(edges):
            labels.setdefault(a,[]).append((j-1)%4)
            labels.setdefault(b,[]).append(j)
        if len(labels)!=4 or any(len(l)!=2 for l in labels.values()):
            continue
        reachable = {0}
        for _ in range(3):
            for i,j in labels.values():
                if i in reachable or j in reachable:
                    reachable.update([i,j])
        if len(reachable)==4:
            return edges
    raise AssertionError(arcs)

def search(d):
    # Labels in order of appearance. The initial directed edge is 0 -> 1.
    seen = {(0,1):0}
    out = [1]+[0]*(d-1)
    counts = Counter()

    def visit(a,high):
        counts[len(seen)] += 1
        if a == 0 and min(out) >= 3:
            counts[0] += 1
            four(tuple(seen))
        for b in range(min(d,high+2)):
            if a == b or (a,b) in seen:
                continue
            # Any successful triple completed now contains this last edge a->b.
            if completes(a,b):
                continue
            seen[a,b] = len(seen)
            out[a] += 1
            visit(b,max(high,b))
            out[a] -= 1
            del seen[a,b]

    def completes(a,b):
        for c in range(d):
            if c in (a,b):
                continue
            for e in ((a,c),(c,a)):
                if e not in seen:
                    continue
                for f in ((b,c),(c,b)):
                    if f not in seen:
                        continue
                    u,v = (e,f) if seen[e] < seen[f] else (f,e)
                    if u[1]!=v[0] and v[1]!=a and b!=u[0]:
                        return True
        return False

    visit(1,1)
    print("210",d,"classes, surviving prefixes by length",sorted(counts.items()))
    return counts

if __name__ == '__main__':
    assert search(5)[0] == 0
    assert search(6)[0] == 2255
