"""ID 126. Raw mismatch counts. Only Python's standard library is needed."""
from itertools import permutations
from collections import Counter


def fourth_roots(points,p):
    if not points:
        yield p
        return
    x,*rest=points
    for length in (1,2,4):
        for tail in permutations(rest,length-1):
            cycle=(x,)+tail
            for i,a in enumerate(cycle):
                p[a]=cycle[(i+1)%length]
            yield from fourth_roots([y for y in rest if y not in cycle],p)


def cycles(d):
    # All d-cycles by fixing the first symbol at zero.
    for tail in permutations(range(1,d)):
        a=(0,)+tail
        h=[0]*d
        for i,j in enumerate(a):
            h[j]=a[(i+1)%d]
        yield h


def defect(h):
    d=len(h)
    return sum(h[(2*i)%d]!=(4*h[i])%d for i in range(d))


def test(n):
    count=0
    best=n
    for f in fourth_roots(list(range(n)),[0]*n):
        count+=1
        e=sum(f[(i+1)%n]!=2*f[i]%n for i in range(n))
        best=min(e,best)
        g=[f[f[i]] for i in range(n)]
        assert all(g[g[i]]==i for i in range(n))
        b=[g[(g[i]+1)%n] for i in range(n)]
        assert defect(b)<=5*e
    return n,count,best


if __name__=='__main__':
    for d in (3,5,7,9):
        counts=Counter(map(defect,cycles(d)))
        assert min(counts)>=2
        print("126 d, min defect, number of minimizing cycles",d,min(counts),counts[min(counts)])
    for n in (3,5,7,9):
        print("126 n, fourth roots, min recurrence errors",*test(n))
    # Optimal recurrence permutations without the fourth-power constraint.
    for n in (81,243,729,2187):
        used=set()
        f=[]
        starts=0
        for x in range(n):
            if x in used:
                continue
            starts+=1
            while x not in used:
                used.add(x)
                f.append(x)
                x=2*x%n
        e=sum(f[(i+1)%n]!=2*f[i]%n for i in range(n))
        assert e==starts
        g=[f[f[i]] for i in range(n)]
        b=[0]*n
        for i in range(n):
            b[g[i]]=g[(i+1)%n]
        assert defect(b)<=5*e
        for d in (3,9):
            c=Counter((i%d,g[i]%d) for i in range(n))
            miss=n-sum(max(c[i,j] for j in range(d)) for i in range(d))
            L={3:2,9:5}[d]
            assert 5*e+4*miss>=min(4,L)*(n//d)
            print("126 n, errors, modulus, best prediction misses",n,e,d,miss)
