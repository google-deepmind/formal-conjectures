"""ID 206. Count first losses directly on residue classes and by a forest formula."""
from math import comb
from collections import Counter

def losses(c, t):
    r = c+1
    if t<r or (t-r)%3:
        return 0
    q,rem = divmod(r*comb(t,(t-r)//3),t)
    assert not rem
    return q

def simulate(x, t, c):
    for i in range(1,t+1):
        c += 2-3*(x%2)
        x = 3*x//2
        if c<0:
            return i,c
    return 0,c

def check():
    T=16
    for k in (0,1,3,5,8,13,20,50,100):
        loss,c = simulate(8,k,0)
        assert not loss
        hist=Counter(simulate(8+(j<<k),k+T,0)[0] for j in range(1<<T))
        assert not any(hist[t] for t in range(1,k+1))
        for t in range(1,T+1):
            assert hist[k+t] == losses(c,t) << (T-t)
        print("206 prefix, credit, losses among 65536 lifts",k,c,(1<<T)-hist[0])
    # Construct the unique earliest failing lift from the first 100 actual parities.
    k=100
    _,c=simulate(8,k,0)
    y=8
    for _ in range(k):
        y=3*y//2
    j=((1-y)*pow(3**k,-1,2**(c+1))) % 2**(c+1)
    assert simulate(8+(j<<k),k+c+1,0)==(k+c+1,-1)
    assert simulate(8,k+c+1,0)[0]==0
    print("206 lift coefficient, first loss",j,k+c+1)
    assert 5**522585 << 350000 < 8**522585

if __name__=='__main__':
    check()
