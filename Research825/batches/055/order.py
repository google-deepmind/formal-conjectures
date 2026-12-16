"""ID 326. Integer residue deletion, crossing collisions, actual prime windows."""
from math import isqrt

def primes(N):
    s=bytearray([1])*(N+1)
    s[:2]=bytes(2)
    for p in range(2,isqrt(N)+1):
        if s[p]:
            s[p*p::p]=bytes((N-p*p)//p+1)
    return [i for i in range(N+1) if s[i]]

def defect(left,right):
    x=0
    for a,b in zip(left,right):
        x+=b-a
        yield x

def construct(k):
    ps=primes(2*k+1)
    N=12*k*k.bit_length()**2
    V=list(range(6,N+1,6))
    for p in ps[2:]:
        occ=[0]*(p//2+1)
        for t in V:
            r=t%p
            occ[min(r,p-r)]+=1
        z=min(range(1,p//2+1),key=lambda j:occ[j])
        V=[t for t in V if t%p not in (z,p-z)]
    l=(len(V)-k+2)//2
    seen={}
    for a in V[:l]:
        for c in V[-l:]:
            d=c-a
            if d in seen:
                x,y=seen[d]
                assert x<a<y<c and x+c==a+y
                mid=V[l:l+k-2]
                L=[x]+mid+[c]
                R=[a]+mid+[y]
                assert all(t<u for A in (L,R) for t,u in zip(A,A[1:]))
                T=list(defect(L,R))
                assert T==[a-x]*(k-1)+[0]
                H=[0]+[-t for t in L]+R
                assert len(set(H))==2*k+1
                assert all(len({h%p for h in H})<p for p in ps)
                return N,len(V),max(H)-min(H),a-x
            seen[d]=(a,c)
    raise AssertionError(k)

for k in range(2,65):
    out=construct(k)
    if k&(k-1)==0:
        print('326 k N pool span defect',k,*out)
for k in (128,256,512):
    print('326 k N pool span defect',k,*construct(k))

P=primes(1000000)
C=[0]*13
first=[None]*13
for n,p in enumerate(P):
    x=0
    for j in range(1,min(12,n,len(P)-1-n)+1):
        x+=P[n-j]+P[n+j]-2*p
        if not x:
            C[j]+=1
            if first[j] is None:
                first[j]=p
                assert 2*j*p==sum(P[n-j:n])+sum(P[n+1:n+j+1])
            break
print('326 first balance counts and centers',C[1:],first[1:])
