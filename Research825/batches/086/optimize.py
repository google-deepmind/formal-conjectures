"""Combine the two exact resultants using the parallelogram identity."""
from pathlib import Path
from runpy import run_path
lib=run_path(str(Path(__file__).with_name("482.py")))
divide,cyclo,product=map(lib.get,['divide','cyclo','product'])
def det(a):
    prev=1
    for i in range(len(a)-1):
        if not a[i][i]:
            j=next(j for j in range(i+1,len(a)) if a[j][i])
            a[i],a[j]=a[j],a[i]
        p=a[i][i]
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                a[j][k],r=divmod(a[j][k]*p-a[j][i]*a[i][k],prev)
                assert r==0
        prev=p
    return abs(a[-1][-1])
Q=10**14
def root(x,d):
    t=x*x*Q**d
    l,r=0,1
    while r**d<=t:r*=2
    while r-l>1:
        m=(r+l)//2
        if m**d<=t:l=m
        else:r=m
    assert l**d<=t<(l+1)**d
    return l
for d in range(2,11,2):
    miss=[]
    for ds in product(range(-1,2),repeat=d//2):
        f=[1,*ds,*reversed(ds[:-1]),1]
        if any(not divide(f,c) for c in cyclo):continue
        for n in range(1,8*d+1):
            rows=[divide([0]*(n+i)+[1],f) for i in range(d)]
            vals=[det([[(r[j] if j<len(r) else 0)+s*(i==j) for j in range(d)] for i,r in enumerate(rows)]) for s in (-1,1)]
            assert all(vals)
            if sum(root(x,d) for x in vals)**d*6**(2*n)>(4*Q)**d*7**(2*n):break
        else:miss.append(ds)
    print("uncertified",d,len(miss),miss[:3])
assert len(miss)==2
for ds in miss:
    f=[1,*ds,*reversed(ds[:-1]),1]
    a=min(sum(v*(s*7)**i*6**(10-i) for i,v in enumerate(f)) for s in (-1,1))
    print("minimum signed test",ds,a)
    assert a<0
