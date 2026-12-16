"""ID 364. Advice allocation and complement diagonal test, no SAT solver."""
from itertools import product
from collections import Counter

def words(m):
    return map(''.join,product('01',repeat=m))

def copies(m,l):
    return 1+(1<<(m-l-1))//((l+1)*(l+2))

def decode(s):
    m=len(s)
    r=int(s,2)
    for l in range(m-1):
        h=copies(m,l)
        if r<h*(1<<l):
            return format(r//h,'0%db'%l) if l else ''
        r-=h*(1<<l)
    return None

def delimit(s):
    return ''.join('1'+b for b in s)+'0'

def bits(s):
    return ''.join('1'+b+'0' for b in s)

def accept(e,x,a,w):
    # All sixteen local truth tables on pairs of bits. Mix advice, x and w.
    u=(x.count('1')+len(a)+w.count('1'))%2
    v=(a.count('1')+len(w)+int(x[-1]))%2
    return e[2*u+v]=='1'

for m in range(2,257):
    assert sum((1<<l)*copies(m,l) for l in range(m-1)) < (1<<m)
for m in range(2,16):
    counts=Counter(map(decode,words(m)))
    assert counts.pop(None)>0
    assert len(counts)==(1<<(m-1))-1
    for a,h in counts.items():
        assert len(a)<=m-2 and h==copies(m,len(a))

m=8
checks=same_fiber=pointwise_fail=0
for e in words(4):
    prefix=delimit(e)
    errors=Counter()
    for s in words(m):
        a=decode(s)
        if a is None:
            continue
        x=prefix+s
        cap=int(s[-2:],2)
        W=[w for i in range(cap+1) for w in words(i)]
        for w in W:
            assert len(delimit(bits(x))+bits(w))==6*len(x)+3*len(w)+1
        val=any(accept(e,x,a,w) for w in W)
        pointwise_fail+=val and any(not accept(e,x,a,w) for w in W)
        for l in range(m-1):
            for b in words(l):
                candidate=all(not accept(e,x,b,w) for w in W)
                errors[b]+=val!=candidate
                checks+=1
                if b==a:
                    assert val!=candidate
                    same_fiber+=1
    assert all(t>=copies(m,len(b)) for b,t in errors.items())
assert pointwise_fail
print('364 allocation lengths 2..256, full decoding 2..15')
print('candidate comparisons, matching advice errors, false pointwise negations',
      checks,same_fiber,pointwise_fail)
