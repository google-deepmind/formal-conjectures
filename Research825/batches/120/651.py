"""Brute-force local budgets in two rooted cycles."""
from itertools import combinations
def check(n):
    cells=range(n*n)
    inside=sum(1<<p for p in cells if p//n and p%n)
    def ball(u,v):
        return sum(1<<((u+i)%n*n+(v+j)%n)
                   for i,j in [(0,0),(1,0),(-1,0),(0,1),(0,-1)])
    masks=[ball(*divmod(p,n)) for p in cells]
    best=[None,None,None]
    for k in range(7):
        counts=[0,0,0]
        for S in combinations(cells,k):
            m=0
            for p in S:m|=masks[p]
            if m&inside!=inside:continue
            counts[0]+=1
            counts[1]+=any((inside>>p)&1==0 for p in S)
            counts[2]+=m==(1<<(n*n))-1
        for j,c in enumerate(counts):
            if c and best[j] is None:best[j]=(k,c)
        if all(best):break
    print(651,n,'(minimum, count) interior, with exterior, full',best)
    return [p[0] for p in best]
assert check(5)==[4,5,5]
assert check(4)[0]==3
