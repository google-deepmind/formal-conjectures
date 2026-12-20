"""Orland et al. witness via daniel-munro/leaps-in-bounds, lower-191.txt."""
from collections import Counter

flips = """0123043103543012304310356301235432135103213543123753210354301350321035630123453213410321345308403645
2031235432136415023124012316301235634721354312301431235432103653012305310345301230531078012
""".replace("\n", "")
assert len(flips)==191 and set(flips)==set('012345678')
P = [0]
for b in flips:
    P.append(P[-1] ^ (1 << int(b)))
assert len(P)==len(set(P))==192
for i,x in enumerate(P):
    for j,y in enumerate(P):
        assert ((x ^ y).bit_count()==1) == (abs(i-j)==1)
print(604, 'edges', len(P)-1, 'ends', P[0], P[-1], 'distance', P[-1].bit_count())

N = [sum(1 << (x ^ (1 << b)) for b in range(9)) for x in range(512)]
def block(A):
    mask=0
    for v in A:
        mask |= N[v] | 1<<v
    return mask

def extend(x,mask,extra=0):
    yield extra
    cand=N[x] & ~mask
    while cand:
        l=cand & -cand
        yield from extend(l.bit_length()-1,mask | N[x] | (1<<x),extra|l)
        cand -= l

i,j=27,152
core=P[i:j+1]
rights=sorted(extend(core[-1],block(core[:-1])), key=int.bit_count)
blocked=[0]*512
for u,path in enumerate(rights):
    while path:
        bit=path & -path
        blocked[bit.bit_length()-1] |= 1<<u
        path-=bit
forbidden=blocked.copy()
for u in range(512):
    for b in range(9):forbidden[u] |= blocked[u ^ (1<<b)]

def count(x,mask,compat,length,left=0):
    global best, num, seen
    seen+=1
    assert compat & 1  # empty right arm is always compatible
    score=length+rights[compat.bit_length()-1].bit_count()
    if score>best:best,num=score,0
    if score==best:
        opt=compat & by_length[best-length]
        num+=opt.bit_count()
        if score>=66:
            while opt:
                bit=opt & -opt
                full=left | rights[bit.bit_length()-1] | sum(1<<v for v in core)
                assert full.bit_count()==score+len(core)
                assert sum((N[v] & full).bit_count() for v in range(512) if full>>v & 1)==2*(score+j-i)
                solutions.add(full)
                opt-=bit
    cand=N[x] & ~mask
    while cand:
        l=cand & -cand
        v=l.bit_length()-1
        count(v,mask|N[x]|(1<<x),compat & ~forbidden[v],length+1,left|l)
        cand -= l

by_length=Counter()
for u,path in enumerate(rights):by_length[path.bit_count()] |= 1<<u
solutions=set()
best=num=seen=0
count(core[0],block(core[1:]),(1<<len(rights))-1,0)
print(604, 'core',j-i,'right paths',len(rights),'left paths',seen,'best',best+j-i,'ways',num)
assert (len(rights),seen,best,num,len(solutions))==(25143,2197147,66,2,2)
assert sum(1<<v for v in P) in solutions
