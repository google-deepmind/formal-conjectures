"""ID 102. Necessary extension block and explicit full-grid paths."""
from itertools import combinations


def valid(A):
    return all((u-x)*(b-y)!=(v-y)*(a-x)
               for (x,y),(u,v),(a,b) in combinations(A,3))


def extensions(A,n,relax=False):
    # -1 is an unknown coordinate in the old part of the grid.
    choices=list(A)
    if relax:
        choices.append((-1,-1))
        choices.extend((i,-1) for i in range(n) if sum(x==i for x,y in A)<2)
        choices.extend((-1,i) for i in range(n) if sum(y==i for x,y in A)<2)
    for x,y in choices:
        B=(A-{(x,y)})|{(n,n)}
        if x>=0:
            B=B|{(x,n)}
        if y>=0:
            B=B|{(n,y)}
        if valid(B):
            yield B


def relaxed():
    level={frozenset()}
    counts=[1]
    while level:
        n=len(counts)-1
        level={B for A in level for B in extensions(A,n,True)}
        counts.append(len(level))
        print('102 extension length, necessary final-block candidates',n+1,len(level))
    return len(counts)-2


def solutions(n):
    def dfs(A,loads):
        i=len(A)//2
        if i==n:
            yield A
            return
        pool=[y for y in range(n) if loads[y]<2]
        forced={y for y in pool if loads[y]+n-i==2}
        for u,v in combinations(pool,2):
            if not forced<={u,v}:
                continue
            B=A|{(i,u),(i,v)}
            if all((x-i)*(b-y)!=(a-i)*(z-y) for y in (u,v) for (x,z),(a,b) in combinations(A,2)):
                loads[u]+=1
                loads[v]+=1
                yield from dfs(B,loads)
                loads[u]-=1
                loads[v]-=1
    yield from dfs(frozenset(),[0]*n)


def exact():
    best={frozenset():(0,[])}
    for n in range(2,8):
        level={A:[A] for A in solutions(n)}
        best={B:min((v+len(A-B),path+[sorted(B)]) for A,(v,path) in best.items()) for B in level}
        counts=[]
        while level:
            counts.append(len(level))
            witness=next(iter(level.values()))
            level={B:path+[B] for A,path in level.items() for B in extensions(A,n+len(path)-1)}
        print('102 initial side, reachable counts by extension depth',n,counts)
        assert all(valid(A) and len(A)==2*(n+j) for j,A in enumerate(witness))
    cost,path=min(best.values())
    assert all(valid(A) and len(A)==2*(i+2) for i,A in enumerate(path))
    assert cost==sum(len(set(A)-set(B)) for A,B in zip(path,path[1:]))
    print('102 minimum total removals for sides 2 to 7, successive costs',cost,
          [len(set(A)-set(B)) for A,B in zip(path,path[1:])])
    print('102 minimizing path by row',[[[y for x,y in a if x==r] for r in range(n)] for n,a in enumerate(path,2)])


if __name__=='__main__':
    assert relaxed()==5
    exact()
