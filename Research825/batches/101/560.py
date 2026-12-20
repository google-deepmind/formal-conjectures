from itertools import combinations
p=101
Q={x*x%p for x in range(1,p)}
assert 2 not in Q and p-1 in Q and len(Q)==50
def cliques(vertices,k):
    if k==0:
        yield ()
        return
    for i,x in enumerate(vertices):
        if len(vertices)-i<k:break
        for t in cliques([y for y in vertices[i+1:] if (y-x)%p in Q],k-1):
            yield (x,)+t
assert not list(cliques(sorted(Q),5))
W=list(cliques(sorted(x for x in Q if (x-2)%p in Q),4))
print(560,len(W),W[:8])
# Support of each common neighbour in the family of K4s.
C=sorted(set().union(*W))
M={x:sum(1<<j for j,t in enumerate(W) if x in t) for x in C}
def hit(u,k):
    if not u:return ()
    if not k:return None
    mx=max((u&m).bit_count() for m in M.values())
    if u.bit_count()>mx*k:return None
    w=W[(u&-u).bit_length()-1]
    for x in sorted(w,key=lambda x:-(M[x]&u).bit_count()):
        r=hit(u&~M[x],k-1)
        if r is not None:return (x,)+r
u=(1<<len(W))-1
for k in range(len(C)+1):
    r=hit(u,k)
    if r is not None:
        assert len(r)==k and all(set(t).intersection(r) for t in W)
        print(560,"active vertices, minimum, cover, edit lower bound",len(C),k,r,2*k)
        break
S=set(C)|{0,2}
def support(a,b):
    return {a,b}|{v for v in range(p) if (v-a)%p in Q and (v-b)%p in Q}
def covers(u,k,cur):
    if not u:
        yield cur
        return
    if not k or u.bit_count()>k*max((u&m).bit_count() for m in M.values()):return
    for x in W[(u&-u).bit_length()-1]:
        yield from covers(u&~M[x],k-1,cur|{x})
V=[support(a,b)&S for a,b in combinations(range(p),2) if (b-a)%p not in Q and (a,b)!=(0,2)]
U=set(covers(u,9,frozenset()))
assert len(W)==96 and k==8 and len(V)==2524 and len(U)==1566
mx=max(sum(len(t-d)<=1 for d in V) for t in U)
print(560,"covers from search, max other compatible insertions",len(U),mx)
assert mx==5
