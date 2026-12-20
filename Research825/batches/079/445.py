"""ID 445. All composite subintervals by incremental prime support."""
from math import isqrt
from collections import Counter

limit=200_000
div=[0]*(limit+1)
for p in range(2,isqrt(limit)+1):
    if not div[p]:
        for x in range(p*p,limit+1,p):
            if not div[x]:
                div[x]=p

def support(x):
    P=[]
    while x>1:
        p=div[x] or x
        P.append(p)
        while x%p==0:
            x//=p
    return P

stat=Counter()
largest=0
examples={}
A=[]
for r in range(4,limit+1):
    if not div[r]:
        A=[]
        continue
    A.append(support(r))
    union=set()
    for k,F in enumerate(reversed(A),1):
        union.update(F)
        assert len(union)>=k
        stat['tested']+=1
        largest=max(k,largest)
        if len(union)==k:
            stat['tight']+=1
            if 'tight' not in examples or k>examples['tight'][1]:
                examples['tight']=r-k+1,k,sorted(union)
        D=k-1
        if max(F)>D or max(A[-1])>D:
            continue
        stat['smooth ends']+=1
        count=[sum(p>D for p in P) for P in A[-k:]]
        pi=sum(not div[x] for x in range(2,D+1))
        assert len(union)==pi+sum(count)
        if count.count(0)>pi:
            stat['smooth abundance']+=1
            examples.setdefault('smooth abundance',(r-k+1,k,count,pi))
        if all(sum(count[:t])<t and sum(count[-t:])<t for t in range(1,k)):
            stat['both walks positive']+=1
            examples.setdefault('both walks positive',(r-k+1,k,count,pi))
print('445',dict(sorted(stat.items())),'maximum length',largest)
print('445 examples',examples)

# Positive control for the failure detector after dropping compositeness.
from math import factorial, prod
def gap(a):
    return len(set().union(*(support(x) for x in a)))-len(a)
a=list(range(4,9))
assert gap(a)==-1 and all(gap(a[i:j])>=0 for i in range(5) for j in range(i+1,6) if j-i<5)
assert not div[5] and not div[7]
# Check the factorial divisibility controlling the excess smooth count
# on all maximal composite runs (including truncation at limit).
def check(a):
    if not a:
        return
    D=len(a)-1
    owners={}
    smooth=[]
    for x in a:
        f=support(x)
        if max(f)>D:
            continue
        smooth.append(x)
        for p in f:
            y=x
            while y%p==0:
                y//=p
            owners[p]=max(owners.get(p,(0,0)),(x//y,x))
    keep=set(smooth)-{x for v,x in owners.values()}
    assert factorial(D)%prod(keep)==0
start=4
for r in range(4,limit+2):
    if r>limit or not div[r]:
        check(range(start,r))
        start=r+1
print('445 factorial divisibility and noncomposite control passed')
