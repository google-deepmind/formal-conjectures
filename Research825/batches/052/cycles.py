"""ID 314. Ternary lifts of Oberwolfach certificates. Pure Python."""
from itertools import chain, combinations_with_replacement

def walecki(m):
    l = (m-1)//2
    for i in range(l):
        offsets = [0]+[z for j in range(1,l) for z in (-j,j)]+[-l]
        yield [m-1]+[(i+z)%(m-1) for z in offsets]

def solve(P):
    m0 = sum(P)
    if len(P)==1:
        return [[h] for h in walecki(m0)]
    m = m0//3
    assert 3*m == m0 and m%6 == 3
    switches = {}
    if P[-1]==2*m:
        left = solve(P[:-1])
        for i,H in enumerate(walecki(m)):
            x,y = H[1:3]
            t = (-x-y)%m
            assert t not in switches
            switches[t] = x,y
            path = H[2:]+H[:2]  # y,...,x
            left[i].append([m+v for v in path]+[2*m+(-v)%m for v in path])
    else:
        grouped = witnesses[P]
        assert grouped
        left = [[] for _ in range((m-1)//2)]
        for g,profile in enumerate(grouped):
            for i,factor in enumerate(solve(profile)):
                left[i].extend([[g*m+v for v in cycle] for cycle in factor])
    need = {v for e in switches.values() for v in e}
    labels = sorted(need)+sorted(set(range(m))-need)
    for t in range(m):
        factor = []
        off = 0
        for L in reversed(P):
            assert L%3==0
            cycle = []
            for z in labels[off:off+L//3]:
                cycle.extend([m+z,2*m+(z+t)%m,(z-t)%m])
            off += L//3
            if t in switches and not factor:
                x,y = switches[t]
                i,j = sorted([cycle.index(m+x),cycle.index(m+y)])
                cycle[i+1:j+1] = reversed(cycle[i+1:j+1])
            factor.append(cycle)
        left.append(factor)
    return left

witnesses = {}

def check(P):
    n = sum(P)
    factors = solve(P)
    assert len(factors)==(n-1)//2
    edges = bytearray(n*n)
    for factor in factors:
        assert sorted(map(len,factor))==list(P) and min(P)>=3
        assert sorted(chain.from_iterable(factor))==list(range(n))
        for cycle in factor:
            for a,b in zip(cycle,cycle[1:]+cycle[:1]):
                e = min(a,b)*n+max(a,b)
                assert a!=b and not edges[e]
                edges[e]=1
    assert sum(edges)==n*(n-1)//2

for m in (3,9,15,21,27,33):
    # one lift with a single cycle and a direct test of triple composition
    for P in ((m,2*m),(m,m,m)):
        witnesses[(m,m,m)]=((m,),)*3
        check(P)
S={(3,)}
for n in (9,27,81):
    grouped = {tuple(sorted(a+b+c)):(a,b,c) for a,b,c in combinations_with_replacement(sorted(S),3)}
    witnesses.update(grouped)
    S = set(grouped) | {a+(2*n//3,) for a in S} | {(n,)}
    for P in sorted(S):
        check(P)
    print("314 order, distinct certified profiles",n,len(S))
P=(3,)
for _ in range(5):
    P=P+(2*sum(P),)
check(P)
print('314 nested lift',P,sum(P),sum(P)*(sum(P)-1)//2)
