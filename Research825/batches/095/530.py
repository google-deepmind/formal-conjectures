"""ID 530. Exact automorphism checks for split permutation bases and D8."""
from itertools import product, permutations

def verify(P, mul, f, p):
    def power(x,n):
        for _ in range(n):
            x=f(x)
        return x
    assert {f(x) for x in P} == set(P)
    assert all(f(mul(x,y))==mul(f(x),f(y)) for x in P for y in P)
    assert all(power(x,p)==x for x in P)
    assert not any(all(mul(g,x)==mul(f(x),g) for x in P) for g in P)

def example(p,n,r,action,other=(),kernel=0):
    # Q=C_r. action sends basis index i to action[i].
    def perm(x,k):
        for _ in range(k):
            x=tuple(x[action.index(i)] for i in range(n))
        return x
    assert sorted(action)==list(range(n)) and perm(tuple(range(n)),r)==tuple(range(n))
    orb={0}
    for _ in range(r):
        orb.update(action[i] for i in list(orb))
    E=list(product(range(p),repeat=n))
    P=list(product(E,range(r)))
    def mul(X,Y):
        x,a=X
        y,b=Y
        return tuple((u+v)%p for u,v in zip(x,perm(y,a))),(a+b)%r
    def f(X):
        x,a=X
        b=sum(x[i] for i in orb)%p
        return tuple((v+(i in other)*b)%p for i,v in enumerate(x)),(a+kernel*b)%r
    verify(P,mul,f,p)
    print("530 p, E rank, Q order, group size, action",p,n,r,len(P),action)

example(3,3,3,(1,2,0),range(3))
example(2,4,4,(1,2,3,0),range(4))
example(2,3,2,(1,0,2),(2,))
example(2,4,2,(1,0,3,2),(2,3))
example(2,2,4,(1,0),kernel=2)

# Every D8 automorphism fixes identity. Enumerate all remaining permutations.
G=tuple(range(8))
def mul(i,j):
    a,b=divmod(i,2)
    c,d=divmod(j,2)
    return 2*((a+(-1)**b*c)%4)+(b+d)%2
def inner(f):
    return any(all(mul(g,x)==mul(f[x],g) for x in G) for g in G)
def sq(f):
    return tuple(f[f[x]] for x in G)
aut=[]
for vals in permutations(G[1:]):
    f=(0,)+vals
    if all(f[mul(i,j)]==mul(f[i],f[j]) for i in G for j in G):
        aut.append(f)
outer=[f for f in aut if not inner(f)]
two=[f for f in outer if sq(f)==G]
four=[f for f in outer if sq(f)!=G and sq(sq(f))==G and inner(sq(f))]
assert (len(aut),len(outer),len(two),len(four))==(8,4,2,2)
verify(G,mul,lambda i: (2*((-(i//2)+i%2)%4)+i%2),2)
print("530 D8 automorphisms, noninner, outer involutions, outer order four with inner square",
      len(aut),len(outer),len(two),len(four))

for p in (2,3):
    E=list(product(range(p),repeat=p+1))
    P=list(product(E,range(p)))
    def nonsplit(X,Y):
        x,i=X
        y,j=Y
        return (tuple((x[a]+y[(a-i)%p])%p for a in range(p))+
                ((x[-1]+y[-1]+(i+j)//p)%p,), (i+j)%p)
    def twist(X):
        x,i=X
        return x[:-1]+(sum(x)%p,),i
    for x in E:
        u=(E[0],0)
        for _ in range(p):
            u=nonsplit(u,(x,1))
        assert u[0][-1]==1 and u[1]==0
    verify(P,nonsplit,twist,p)
    print("530 nonsplit group size and generator lifts",len(P),len(E))
