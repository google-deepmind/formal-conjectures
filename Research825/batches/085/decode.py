"""Reproduce the Keith bound's decoder. Python 3, exact arithmetic."""
from itertools import product

def windows(b,k):
    # Build the impulse sequence directly from windows for a redundant check.
    M=[0]*(k+1)
    w=[0]*(k-1)+[1]
    while True:
        t=1+sum(M[-k:])
        M.append(t)
        if t>=3*b**k:
            break
        w=w[1:]+[sum(w)]
        assert w[-1]==t-M[-1-k]
        if (b-1)*k*t<b**(k-1):
            continue
        h=1
        while h<k and (2 if b==2 else 1)*b**(k-h)>t:
            h+=1
        W=[b**(k-i)+M[-1-i] for i in range(1,k+1)]
        assert all(x>sum(W[i+1:]) for i,x in enumerate(W))
        assert sum(W[h:])<t
        yield t,h,W

def decode(b,k):
    out=set()
    for t,h,W in windows(b,k):
        for prefix in product(range(b),repeat=h):
            if prefix[0]==0:
                continue
            total=sum(x*w for x,w in zip(prefix,W))
            for even in product(range(0,b,2),repeat=k-h):
                acc=total+sum(x*w for x,w in zip(even,W[h:]))
                rem=(-acc)%t
                word=list(prefix)
                for x,w in zip(even,W[h:]):
                    bit=int(rem>=w)
                    rem-=bit*w
                    word.append(x+bit)
                if rem or max(word)>=b:
                    continue
                if sum(x*w for x,w in zip(word,W))!=t*sum(word):
                    continue
                N=0
                for d in word:
                    N=b*N+d
                out.add(N)
    return out

def direct(b,k):
    out=set()
    for N in range(b**(k-1),b**k):
        w=[N//b**j%b for j in reversed(range(k))]
        while w[-1]<N:
            w=w[1:]+[sum(w)]
        if w[-1]==N:
            out.add(N)
    return out

for b in range(2,11):
    for k in range(2,101):
        assert list(windows(b,k))
    k=2
    counts=[]
    while b**k<=100000:
        got=decode(b,k)
        assert got==direct(b,k)
        counts.append(len(got))
        k+=1
    print(b,"through length",k-1,"counts",counts)
