"""ID 113. Distinct unit-circle zeros via primitive integer Sturm chains."""
from itertools import product
from math import gcd


def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [x//d for x in p]


def next_term(a,b):
    # Positive scaling of the negative remainder preserves signs.
    t = abs(b[-1])
    s = 1 if b[-1] > 0 else -1
    while len(a) >= len(b):
        k = len(a)-len(b)
        r = a[-1]*s
        a = [x*t for x in a]
        for j,y in enumerate(b):
            a[k+j] -= r*y
        a = primitive(a)
    return [-x for x in a]


def sign_at(p,x):
    val = sum(p[::2])+x*sum(p[1::2])
    return (val>0)-(val<0)


def count(p):
    assert sign_at(p,1)>0
    end = int(sign_at(p,-1)==0)
    while not sign_at(p,-1):
        a = p[::-1]
        for i in range(1,len(a)):
            a[i] -= a[i-1]
        assert a[-1]==0
        p = a[-2::-1]
    chain = [p,primitive([i*t for i,t in enumerate(p)][1:])]
    while chain[-1]:
        chain.append(next_term(chain[-2],chain[-1]))
    def changes(x):
        signs = [s for q in chain if (s:=sign_at(q,x))]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return 2*(changes(-1)-changes(1))+end


def polynomial(mults):
    t, u = [1],[0,1]
    out = [0]*len(mults)
    for m in mults:
        for i,x in enumerate(t):
            out[i] += m*x
        t,u = u, [2*x-y for x,y in zip([0]+u,t+[0,0])]
    return primitive(out)


def search(d):
    best = {}
    seen = 0
    for tup in product(range(3),repeat=d):
        for c in (0,1):
            m = (c,)+tup
            n = sum(m)
            if n==0:
                continue
            seen += 1
            if n in best and best[n][0]==(0 if n==1 else 1 if n==2 else 2):
                continue
            z = count(polynomial(m))
            if n not in best or z<best[n][0]:
                best[n] = (z,m)
    print('113 profiles visited',seen)
    for n,(z,m) in sorted(best.items()):
        if 3<=n<=10 or n==12:
            assert z==2 and count(polynomial(m))==2
        if n==11 and d==9:
            assert z==4
        A = [x for i,a in enumerate(m) for x in (i,-i)[:a]]
        print('113 n, minimum in box, witness',n,z,A)


if __name__=='__main__':
    for i in range(1,12):
        assert count(polynomial([0]*i+[1]))==2*i
        assert count(polynomial([1]+[0]*(i-1)+[1]))==i
    # Expected global optima and the next unresolved box value.
    search(9)
