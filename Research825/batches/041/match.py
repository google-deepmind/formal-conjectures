"""ID 253. Exact one-row optimum on all binary XOR orders at size eight."""
from itertools import permutations
from collections import Counter

def representatives():
    # Normalize order[0] to zero and the first three independent vectors to 1,2,4.
    for p in permutations(range(3,8)):
        if next(v for v in p if v!=3)==4:
            yield (0,1,2)+p

def optimize(r):
    # Exclude blockers not involving man 0, keep a mask of dangerous women.
    n=len(r)
    N=1<<n
    table=[[0]*N for _ in range(n)]
    rank=[[r[i^j] for j in range(n)] for i in range(n)]
    base=eligible=0
    for p in permutations(range(n)):
        assigned=[row[w] for row,w in zip(rank,p)]
        for i in range(1,n):
            row=rank[i]
            if any(assigned[j]<row[w]<assigned[i] for j,w in enumerate(p)):
                break
        else:
            mask=sum(1<<w for j,w in enumerate(p) if assigned[j]<r[w])
            table[p[0]][mask]+=1
            base+=all(not (mask>>w&1) or r[w]>r[p[0]] for w in range(n))
            eligible+=1
    # Subset zeta transform. table[w][S] counts danger masks contained in S.
    for row in table:
        for i in range(n):
            bit=1<<i
            for s in range(N):
                if s&bit:
                    row[s]+=row[s^bit]
    best=[0]*N
    ways=[0]*N
    ways[0]=1
    for s in range(1,N):
        for w in range(n):
            if s>>w&1:
                rest=s^(1<<w)
                score=best[rest]+table[w][rest]
                if score>best[s]:
                    best[s],ways[s]=score,0
                if score==best[s]:
                    ways[s]+=ways[rest]
    # Enumerate each reporting order as an independent check on the DP.
    scores=Counter()
    examples={}
    for order in permutations(range(n)):
        remaining=N-1
        score=0
        for w in order:
            remaining^=1<<w
            score+=table[w][remaining]
        scores[score]+=1
        examples.setdefault(score,order)
    assert max(scores)==best[-1]==base and scores[base]==ways[-1]==1
    runner_up=sorted(scores)[-2]
    if r==tuple(range(n)):
        for score in [base,runner_up]:
            order=examples[score]
            # Independent direct test from the two rank matrices.
            men=[tuple(order.index(x) for x in range(n))]+rank[1:]
            women=[[n-1-r[i^j] for i in range(n)] for j in range(n)]
            total=0
            for mu in permutations(range(n)):
                inv=[mu.index(j) for j in range(n)]
                total+=all(men[i][j]>=men[i][mu[i]] or women[j][i]>=women[j][inv[j]]
                           for i in range(n) for j in range(n))
            assert total==score
            print("direct",order,total)
    return base,best[-1],ways[-1],runner_up,eligible

if __name__=="__main__":
    counts=Counter()
    for order in representatives():
        ranks=tuple(order.index(x) for x in range(8))
        counts[optimize(ranks)]+=1
    print("base, optimum, optimal orders, second, surviving permutations -> orbit count")
    for record,qty in sorted(counts.items()):
        print(record,qty)
    assert sum(counts.values())==30
    assert max(t[1] for t in counts)==268
    print("best changed order",max(t[3] for t in counts))
