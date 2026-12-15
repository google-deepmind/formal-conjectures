"""Reduce collision equations over arbitrary extensions of prime fields."""
from collections import Counter
from itertools import combinations_with_replacement
def system(a,b,s,t,c):
    S=[i for i in range(a+1) if s>>i&1]
    T=[i for i in range(b+1) if t>>i&1]
    N=Counter(i+j for i in S for j in T)
    assert all((N[i+j]==1)==(N[i]==N[j]==1) for i in S for j in T)
    assert c==sum(1<<j for j in N)
    z=[i for i in S if N[i]>1]+[i+a+1 for i in T if N[i]>1]
    k=len(z)
    eq=[]
    for n in N:
        if N[n]==1:continue
        row=[()]
        for i in S:
            if n-i in T:row.append(tuple(z.index(v) for v in (i,n-i+a+1) if v in z))
        eq.append(row)
    return k,eq

def addto(out, a, scale, p):
    for m,c in a.items():
        t=(out.get(m,0)+scale*c)%p
        if t:out[m]=t
        elif m in out:del out[m]

def prove(k,eq,p,D=2):
    # Exponent digits base 8. The top digit counts total degree.
    tag=1<<(3*k)
    X=[tag+(1<<(3*i)) for i in range(k)]
    rows=[]
    for r in eq:
        row={}
        for t in r: addto(row,{sum(X[i] for i in t):1},1 if t else -1,p)
        if row:rows.append(row)
    active=set(X)
    while True:
        piv={}
        lin={}
        for v in rows:
            while v:
                m=max(v)
                if m==0:return True
                if m not in piv:
                    c=pow(v[m],-1,p)
                    piv[m]={t:(w*c)%p for t,w in v.items()}
                    if m<2*tag:lin[m]=piv[m]
                    break
                addto(v,piv[m],-v[m],p)
        if not lin:break
        rows=[]
        for m,v in piv.items():
            if m in lin:continue
            for x in sorted(lin,reverse=True):
                # replace x in every term, with linear substitutes
                while True:
                    hit=[a for a in v if a&(x-tag) or a&((x-tag)*2)]
                    if not hit: break
                    for a in hit:
                        c=v.get(a,0)
                        if c:addto(v,{a-x+b:y for b,y in lin[x].items()},-c,p)
            if v:rows.append(v)
        active-=lin.keys()
    if D<3:return False
    extra=list(piv.values())
    for d in range(1,D-1):
        for v in extra:
            for mon in combinations_with_replacement(active,d):
                mm=sum(mon)
                row={a+mm:c for a,c in v.items()}
                while row:
                    j=max(row)
                    if j==0:return True
                    if j not in piv:
                        c=pow(row[j],-1,p)
                        piv[j]={t:(w*c)%p for t,w in row.items()}
                        break
                    addto(row,piv[j],-row[j],p)
    return False

if __name__=='__main__':
    import sys
    assert __debug__, "run without -O"
    out=Counter()
    def read(path,limit):
        bag=set()
        total=0
        n=4
        count=0
        for line in open(path):
            words=line.split()
            if words[0]=='degree':
                assert int(words[1])==n and int(words[-1])==count
                total+=int(words[3])
                n+=1
                count=0
                continue
            assert words[0]=='candidate'
            v=tuple(map(int,words[1:]))
            assert v[0]+v[1]==n and v not in bag
            bag.add(v)
            count+=1
        assert n==limit+1 and not count
        return bag,total
    limit=int(sys.argv[3])
    direct,tests=read(sys.argv[1],27)
    dfs,nodes=read(sys.argv[2],limit)
    assert direct=={v for v in dfs if v[0]+v[1]<=27}
    print("Independent enumeration through 27:",tests,"pairs,",len(direct),"survivors")
    print("DFS through",limit,":",nodes,"nodes,",len(dfs),"survivors")
    for a,b,s,t,c in sorted(dfs,key=lambda v:sum(v[:2])):
        k,eq=system(a,b,s,t,c)
        for p,d in [(2,2),(3,2),(5,2),(2,3),(3,3),(5,3),(2,4),(3,4)]:
            if prove(k,eq,p,d):
                out[p,d]+=1
                break
        else:
            raise RuntimeError(("unresolved",a,b,s,t,c))
    print("Refuted by (prime, degree):",sorted(out.items()))
    assert sum(out.values())==len(dfs)
