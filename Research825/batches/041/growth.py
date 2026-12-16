"""ID 254. Check cyclic block substitutions by permutations and every pair."""
from itertools import permutations, product

def stable(A,B,f):
    inv=[0]*len(f)
    for i,j in enumerate(f):
        inv[j]=i
    return not any(A[i][j]<A[i][f[i]] and B[j][i]<B[j][inv[j]]
                   for i in range(len(f)) for j in range(len(f)))

def ranks(m,n):
    # Men place the next group second. Women put the current group last.
    # In diagonal blocks women's first local choices form the identity.
    # In successor blocks men's first local choices form the identity.
    def rank(i,j,men):
        a,b=i//n,j//n
        t=(b-a)%m
        r=(j-i-(1 if t==0 else 0))%n
        return t*n+r if men else (m-1-t)*n+n-1-r
    return ([[rank(i,j,True) for j in range(m*n)] for i in range(m*n)],
            [[rank(i,j,False) for i in range(m*n)] for j in range(m*n)])
def sols(A,B):
    return [f for f in permutations(range(len(A))) if stable(A,B,f)]
for m,n in [(2,2),(2,3),(3,2),(2,4),(4,2),(3,3)]:
    A,B=ranks(m,n)
    big=sols(ranks(m,1)[0],ranks(m,1)[1])
    blocks=set()
    for g in big:
        lists=[]
        for i,j in enumerate(g):
            lists.append(sols([row[j*n:j*n+n] for row in A[i*n:i*n+n]],
                              [row[i*n:i*n+n] for row in B[j*n:j*n+n]]))
        assert all(len(q)==n for q in lists)
        for ps in product(*lists):
            blocks.add(tuple(g[i]*n+ps[i][j] for i in range(m) for j in range(n)))
    mixed={tuple(((i+(s>>j&1))%m)*n+j for i in range(m) for j in range(n))
           for s in range(1,2**n-1)}
    assert len(blocks)==len(big)*n**m and len(mixed)==2**n-2 and not blocks & mixed
    entire=set(sols(A,B))
    assert blocks|mixed<=entire
    print("254 m n uniform mixed total",m,n,len(blocks),len(mixed),len(entire))

# Universal necessary inequality for the proposed limit, ceiling rounded upwards.
den=10**11
upper=228014207219
for n in [2,3,4,8,16]:
    p,q=upper**(n*n-1),den**(n*n-1)
    lo,hi=0,3**n
    while lo+1<hi:
        mid=(lo+hi)//2
        if (mid**(n+1)+2**n-2)*q<p: lo=mid
        else: hi=mid
    print("254 first sufficient count to refute the common limit",n,hi)
