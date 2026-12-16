"""ID 266. Three changed rows of an odd prime addition table."""
from itertools import permutations
from collections import Counter

def run(p,a):
    rows=(0,1,a)
    # inv[c][i] is current row index carrying original row i's symbol.
    inv=[]
    chosen=[0]*3
    opts=[[(perm,tuple(1<<((c+r)%p) for r in rows))
            for perm in permutations(range(3))] for c in range(p)]
    h=Counter()
    def visit(c):
        if c==p:
            s=sum(inv[j][i]!=i for j in range(p) for i in range(3))
            good=untouched=0
            witness=None
            triple=0
            for d in range(1,p-1):
                for b in range(p):
                    u,v,w=inv[b][0],inv[(d+b)%p][1],inv[(d*a+b)%p][2]
                    triple+=(u==v==w)
                    if u!=v and v!=w and w!=u:
                        good+=1
                        untouched+=(u,v,w)==(0,1,2)
                        witness=(d,b)
            squares=sum(sum(perm[i]==j for perm in inv)**2 for i in range(3) for j in range(3))
            assert 2*good==squares-p*p+4*triple-4*p
            assert untouched>=3*(p-1)//2-s
            assert witness is not None, (p,rows,inv)
            # Directly check one selector in the modified square.
            d,b=witness
            col=[(d*i+b)%p for i in range(p)]
            old=col.copy()
            for i,r in enumerate(rows):
                col[rows[inv[old[r]][i]]]=old[r]
            def entry(r,c):
                if r in rows:
                    r=rows[inv[c].index(rows.index(r))]
                return (r+c)%p
            assert len(set(col))==len({entry(r,c) for r,c in enumerate(col)})==p
            h[good,untouched,s]+=1
            return
        for perm,masks in opts[c][:1 if c==0 else 6]:
            if any(chosen[j]&masks[i] for i,j in enumerate(perm)):
                continue
            inv.append(perm)
            for i,j in enumerate(perm):
                chosen[j]|=masks[i]
            visit(c+1)
            for i,j in enumerate(perm):
                chosen[j]^=masks[i]
            inv.pop()
    visit(0)
    return h

def cases(p):
    remaining=set(range(2,p))
    while remaining:
        a=min(remaining)
        remaining-={((z-x)*pow(y-x,-1,p))%p for x,y,z in permutations((0,1,a))}
        yield a

if __name__=="__main__":
    total=miss=0
    for p in (5,7,11,13,17,19):
        for a in cases(p):
            h=run(p,a)
            total+=sum(h.values())
            miss+=sum(v for (g,t,s),v in h.items() if not t)
            print(p,a,sum(h.values()),min(h)[0],sum(v for (g,t,s),v in h.items() if not t),flush=True)
    print("total and no untouched",total,miss)
