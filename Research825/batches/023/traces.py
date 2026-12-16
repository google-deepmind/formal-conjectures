"""ID 119. Exact finite decoder and dual-prior certificates."""
from collections import Counter
from itertools import product


def histogram(n,m):
    words = [''.join(x) for x in product('01',repeat=n)]
    rows = [Counter(''.join(i for i,j in zip(x,z) if j)
                    for z in product([0,1],repeat=n)) for x in words]
    patterns = [tuple(row[y] for row in rows) for y in sorted(set().union(*rows))]
    c = Counter({(1,)*len(words):1})
    for _ in range(m):
        d = Counter()
        for a,t in c.items():
            support = [i for i,x in enumerate(a) if x]
            for b in patterns:
                if sum(bool(b[i]) for i in support)<2:
                    continue
                d[tuple(x*y for x,y in zip(a,b))] += t
        c = d
    return c


def bounds(c,w):
    bayes = 0
    loss = [0]*len(w)
    for a,t in c.items():
        scores = [p*x for p,x in zip(w,a)]
        best = max(scores)
        bayes += (sum(scores)-best)*t
        winners = [i for i,s in enumerate(scores) if s==best]
        for i,x in enumerate(a):
            loss[i] += x*t
        q,r = divmod(t,len(winners))
        for j,i in enumerate(winners):
            loss[i] -= a[i]*(q+(j<r))
    return bayes, loss


def certify(n,m,prior,decoder):
    prev = histogram(n,m-1)
    bayes,_ = bounds(prev,prior)
    assert 10*bayes > sum(prior)*2**(n*(m-1))
    now = histogram(n,m)
    _,loss = bounds(now,decoder)
    assert 10*max(loss) <= 2**(n*m)
    print("119 n,m, prior loss numerator/denominator, worst decoder loss numerator/denominator",
          n,m,bayes,sum(prior)*2**(n*(m-1)),max(loss),2**(n*m))


def expand(w):
    return [w[i] for i in [0,1,2,3,2,4,5,1,1,5,4,2,3,2,1,0]]


if __name__=="__main__":
    certify(2,6,[1,8,8,1],[1,12,12,1])
    certify(3,9,[1,46,92,46,46,92,46,1],[1,46,138,46,46,138,46,1])
    certify(4,12,expand([1,39,264,106,791,445]),expand([1,37,306,100,917,516]))
