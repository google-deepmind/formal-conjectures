"""All real sequences with at most three levels, k <= 20. Python 3."""
from math import comb

def test(n,k):
    total=comb(n,k)
    goal=comb(n-1,k-1)
    choose=[[comb(i,j) for j in range(k+1)] for i in range(n+1)]
    scale=(n*k)**2
    profiles=intervals=sharp=0
    for b in range(n-1):
        for c in range(1,(n-b)//2+1):
            a=n-b-c
            # c <= a by simultaneously checking the reflected sequence.
            events={}
            live=tied=0
            first_out=scale+1
            last_out=-1
            for j in range(min(b,k)+1):
                slope=n*j-k*b
                for l in range(max(0,k-j-a),min(c,k-j)+1):
                    w=choose[b][j]*choose[c][l]*choose[a][k-j-l]
                    start=n*l-k*c
                    end=start+slope
                    if start==end==0:
                        tied+=w
                    elif start>0 or start==0 and slope>0:
                        live+=w
                    if start*end<0:
                        rank=(-start*scale)//slope
                        # Outside the top star (or reflected top star).
                        if l==0:
                            assert slope>0
                            first_out=min(first_out,rank)
                        if j+l==k:
                            assert slope>0
                            last_out=max(last_out,rank)
                    else:
                        if l==0 and max(start,end)>0: first_out=-1
                        if j+l==k and min(start,end)<0: last_out=scale+1
                    if start*end<0:
                        events[rank]=events.get(rank,0)+(w if slope>0 else -w)
            lo=hi=live
            left=-1
            for u in sorted(events)+[scale+1]:
                if live+tied==goal: assert c==1 and left<first_out
                if total-live==goal: assert a==1 and u>last_out
                if u>scale: break
                left=u
                live+=events[u]
                if live<lo: lo=live
                if live>hi: hi=live
            assert lo+tied>=goal and total-hi>=goal, (n,k,a,b,c)
            profiles+=1
            assert (lo+tied==goal or total-hi==goal)==(c==1)
            intervals+=1+len(events)
            if lo+tied==goal or total-hi==goal:
                sharp+=1
    return profiles,intervals,sharp

if __name__=='__main__':
    counts=[0,0,0]
    for k in range(1,21):
        # n=4k is the partition case. n>=5k follows by induction.
        for n in range(4*k+1,5*k):
            counts=[a+b for a,b in zip(counts,test(n,k))]
        if k>=3:
            assert comb(3*k-2,k)<comb(3*k,k-1)
        if k%5==0: print(k,*counts,flush=True)
    assert counts==[209450,7434198,11780]
