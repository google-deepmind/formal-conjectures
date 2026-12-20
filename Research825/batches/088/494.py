"""ID 494. Two additional Boolean linear forms, all support patterns up to permutation."""
from itertools import product
from collections import Counter

r=9
I=range(r)
std=[tuple(int(i==j) for i in I) for j in I]
rows=list(product((0,1),repeat=r))
def dot(a,x):
    return sum(u*v for u,v in zip(a,x))

stats=Counter()
tests=0
for n11 in range(r+1):
    for n10 in range(r-n11+1):
        for n01 in range(r-n11-n10+1):
            a=tuple(int(i<n11+n10) for i in I)
            b=tuple(int(i<n11 or n11+n10<=i<n11+n10+n01) for i in I)
            forms=std+[a,b]
            T=[x for x in rows if dot(a,x)<=1 and dot(b,x)<=1]
            assert all(x in T for x in std)
            if sum(a)<sum(b):
                a,b=b,a
            t=0
            shared=set()
            residual={}
            if sum(a)>=4:
                t=1
                basis=[i for i in I if a[i]][:4]
                shared.update(basis)
                for c in forms:
                    for j in basis:
                        u=c[j]
                        diff=[i for i in I if i not in shared and c[i]!=u*a[i]]
                        if len(diff)<=3:
                            residual[c]=(u,diff)
                            break
                    else:
                        assert c==b
                        t=2
                        for j in basis:
                            i=next(i for i in I if i not in shared and b[i]!=b[j]*a[i])
                            shared.add(i)
                        break
            assert len(shared)==4*t
            assert len(T)*4**t<=2**r*3**t
            stats[t]+=1
            for x in T:
                for c in forms:
                    if t==0:
                        assert sum(c)<=3
                        value=sum(x[i] for i in I if c[i])
                    elif t==1:
                        u,diff=residual[c]
                        value=u*dot(a,x)+sum((c[i]-u*a[i])*x[i] for i in shared.union(diff))
                    else:
                        assert c in (a,b) or c in std
                        value=dot(a,x) if c==a else dot(b,x) if c==b else x[c.index(1)]
                    assert value==dot(c,x) in (0,1)
                    tests+=1
assert sum(stats.values())==220
print("494 rank 9 forms, t histogram",sorted(stats.items()),"outputs",tests)
