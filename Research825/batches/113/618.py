"""Small-order sharpness experiment. Bit i of row j encodes j -> i."""
from itertools import permutations
from collections import Counter

def bits(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask-=b

def canonical(rows):
    # Refine cells by out-degree in each cell before individualizing a tie.
    def go(cells):
        while True:
            new=[]
            for C in cells:
                if C.bit_count()==1:
                    new.append(C)
                    continue
                groups={}
                for v in bits(C):
                    k=tuple((rows[v]&D).bit_count() for D in cells)
                    groups[k]=groups.get(k,0) | 1<<v
                new.extend(groups[k] for k in sorted(groups))
            if len(new)==len(cells):break
            cells=new
        for i,C in enumerate(cells):
            if C.bit_count()>1:
                return min(go(cells[:i]+[1<<v,C^(1<<v)]+cells[i+1:]) for v in bits(C))
        return tuple(sum(1<<j for j,D in enumerate(cells) if rows[C.bit_length()-1]&D)
                     for C in cells)
    return go([(1<<len(rows))-1])

def hosts(prev,k):
    nxt={}
    for T in prev:
        for A in range(1<<(k-1)):
            rows=tuple(row if A>>i&1 else row|1<<(k-1) for i,row in enumerate(T))+(A,)
            nxt[canonical(rows)]=rows
    return list(nxt.values())

def trees(prev,k):
    nxt={}
    for T in prev:
        for i in range(k-1):
            for d in (0,1):
                e=T+[(i,d)]
                key=min(tuple(sorted((p[v],p[j]) if t else (p[j],p[v])
                                     for j,(v,t) in enumerate(e,1)))
                        for p in permutations(range(k)))
                nxt[key]=e
    return list(nxt.values())

def embeds(T,G):
    full=(1<<len(G))-1
    image=[0]*len(G)
    def go(i,free):
        if i>len(T):return True
        if not i:cand=free
        else:
            p,forward=T[i-1]
            row=G[image[p]]
            cand=free & (row if forward else ~row)
        for z in bits(cand):
            image[i]=z
            if go(i+1,free^(1<<z)):return True
        return False
    return go(0,full)

H=[(0,)]
A=[[]]
for n in range(2,6):
    A=trees(A,n)
    assert len(A)==[0,0,1,3,8,27][n]
    if n>2:H=hosts(H,2*n-3)
    losses=Counter()
    for G in H:
        failed=sum(not embeds(T,G) for T in A)
        regular=all(x.bit_count()==n-2 for x in G)
        losses[regular,failed]+=1
    assert all(f==(1 if n==2 else 2)*reg for reg,f in losses)
    assert len(H)==[0,0,1,2,12,456][n]
    print(618,n,'short hosts',len(H),sorted(losses.items()))
    H=hosts(H,2*n-2)
    assert len(H)==[0,0,1,4,56,6880][n]
    assert all(embeds(T,G) for G in H for T in A)
    print(618,n,'target hosts',len(H),'trees',len(A))
