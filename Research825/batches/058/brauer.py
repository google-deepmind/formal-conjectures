"""ID 340. Symmetric groups via the Frobenius coefficient formula."""
from math import prod, factorial
from collections import Counter, defaultdict
from functools import lru_cache

def partitions(n,maximum):
    if n==0:
        yield ()
    for i in range(min(n,maximum),0,-1):
        for rest in partitions(n-i,i):
            yield (i,)+rest

@lru_cache(None)
def char(beta,mu):
    if not mu:
        return int(beta==tuple(reversed(range(len(beta)))))
    s=0
    for i,b in enumerate(beta):
        t=b-mu[0]
        if t>=0 and t not in beta:
            a=list(beta)
            a[i]=t
            sign=(-1)**sum(x>t for x in beta[i+1:])
            s+=sign*char(tuple(sorted(a,reverse=True)),mu[1:])
    return s

def part(x,p):
    d=1
    while x%(p*d)==0:
        d*=p
    return d

def run(n,p):
    L=list(partitions(n,n))
    J=range(len(L))
    N=factorial(n)
    Z=[prod(i**m*factorial(m) for i,m in Counter(t).items()) for t in L]
    sizes=[N//z for z in Z]
    X=[[char(tuple(t+len(l)-1-i for i,t in enumerate(l)),mu)
        for mu in L] for l in L]
    for i in J:
        for j in range(i+1):
            assert sum(X[k][i]*X[k][j] for k in J)==(Z[i] if i==j else 0)
    d=[x[-1] for x in X]
    assert min(d)>0
    groups=defaultdict(list)
    for k in J:
        w=[sizes[j]*X[k][j] for j in J]
        assert all(v%d[k]==0 for v in w)
        groups[tuple(v//d[k]%p for v in w)].append(k)
    P=part(N,p)
    tally=[0]*5
    for w,B in groups.items():
        C=[sum(d[k]*X[k][j] for k in B) for j in J]
        assert all(c%P==0 for c in C)
        D={part(Z[j],p) for j,c in enumerate(C) if c%(P*p) and w[j]}
        assert len(D)==1
        D,=D
        assert len(B)<=D
        e=P//D
        A=[part(s,p) for s in sizes]
        V=[[X[k][j]*A[j]//e for k in B] for j in J]
        assert all(X[k][j]*A[j]%e==0 for k in B for j in J)
        H=[part(d[k],p)//e for k in B]
        assert min(H)>0
        T=[w[j]*pow(sizes[j]//A[j],-1,p)%p for j in J]
        one=min(sum(t*t for t in V[j]) for j in J if T[j])
        assert all(t%h==0 for v in V for t,h in zip(v,H))
        V=[[t//h for t,h in zip(v,H)] for v in V]
        single=min(sum(t*t for t in V[j]) for j in J if T[j])
        two=min([single]+[sum((a+sign*b)**2 for a,b in zip(V[i],V[j]))
               for i in J for j in range(i) for sign in (-1,1) if (T[i]+sign*T[j])%p])
        assert two>=len(B) and one>=sum(h*h for h in H)
        if n==6 and p==3 and 0 in B:
            assert D==len(B)==9
            z=(-1,-1,-1,-1,-1,1,1,1,-1)
            w=[1 if d[k]//part(d[k],p)%3==1 else -1 for k in B]
            def dot(v):
                return sum(a*b for a,b in zip(z,v))
            assert all(dot(v)%9==0 for v in V)
            assert dot(w)==-3
            print("340 obstruction", [L[k] for k in B],w,dot(w))
        if n in (6,8,13) and 0 in B and p in (2,3):
            print("340 principal",n,p,len(B),D,one,single,two)
        if len(B)>1:
            tally[0]+=1
            tally[1]+=one<=D
            tally[2]+=single<=D
            tally[3]+=two<=D
            tally[4]+=two<single
            if two<=D<single:
                print("340 pair gain",n,p,L[B[0]],len(B),D,single,two)
    return tally

for n in range(3,14):
    results=[run(n,p) for p in (2,3,5,7,11,13) if p<=n]
    print('340 n nonsingleton raw normalized pair improved',n,*map(sum,zip(*results)))
