from itertools import accumulate,combinations
def W(r,s):
    return [1]*r+[r+1]+[2*r+1]*r+[4*r+3]*s+[2*r+2]*(r+1)+[1]*r
def mask(A):return sum(1<<x for x in A)
def diffs(A):
    a=mask(A)
    v=0
    for x in A:v|=a>>x
    return v
def check(r,s):
    P=list(accumulate(W(r,s),initial=0))
    S=set(P)
    L=P[-1]
    m=len(P)
    assert 3*L+2+(2*r+1-s)**2==m*(m+1)
    full=(1<<(L+1))-1
    assert diffs(S)==full
    outside=set(range(L+1))-S
    result=[0,0]
    for count in (1,2):
        for rem in combinations(P[1:-1],count):
            A=S-set(rem)
            miss=full^diffs(A)
            k=miss.bit_length()-1
            X={x for x in outside if x+k in A or x-k in A or count==2 and (x+k in outside or x-k in outside)}
            if not miss:X=outside
            for x in X:
                left=miss&~(mask({abs(x-a) for a in A}))
                if count==1:
                    result[0]+=not left
                    continue
                q=left.bit_length()-1
                B=A|{x}
                Y=outside if not left else {a+e for a in B for e in [q,-q] if a+e in outside}
                for y in Y:
                    if y==x or (y in X and y<x):continue
                    if all(y+i in B or y-i in B for i in range(1,L+1) if left>>i&1):
                        assert diffs(B|{y})==full
                        result[1]+=1
    return result
for r in range(1,5):
    for d in range(-2,5):
        s=2*r+d
        print(607,r,s,sum(W(r,s)),check(r,s),flush=True)
