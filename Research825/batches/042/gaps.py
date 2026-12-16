"""ID 264. Consecutive positive root gaps and their integer resultants."""
from math import isqrt

def H(d,s):
    t=[1]
    h=[1]+[0]*(d-1)
    for j in range(d-1):
        t=[x*(j+s)+y for x,y in zip(t+[0],[0]+t)]
        for i,v in enumerate(t):
            h[i]+=v
    return h

def resultant(a,b):
    f,g=H(a,0),H(b,a)
    A=[[0]*i+f+[0]*(b-2-i) for i in range(b-1)]
    A+=[[0]*i+g+[0]*(a-2-i) for i in range(a-1)]
    last=1
    for i in range(len(A)-1):
        z=next(j for j in range(i,len(A)) if A[j][i])
        A[i],A[z]=A[z],A[i]
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):
                v=A[i][i]*A[j][k]-A[j][i]*A[i][k]
                assert v%last==0
                A[j][k]=v//last
        last=A[i][i]
    return abs(A[-1][-1])
D=14
R={(a,b):resultant(a,b) for a in range(2,D+1) for b in range(2,D+1)}
assert all(R.values()) and all(z<=(2*D+1)**(2*D*D) for z in R.values())
print('264 resultants, maximum, first three',len(R),max(R.values()),list(R.items())[:3])
hits=[]
num=zeros=0
for p in range(3,6001,2):
    if any(p%i==0 for i in range(2,isqrt(p)+1)):
        continue
    num+=1
    w=[1]*p
    for i in range(p-1,0,-1):
        w[i]=(1+i*w[(i+1)%p])%p
    assert w[-1]==0 and w[1]!=0
    z=[i for i in range(p) if w[i]==0]
    zeros+=len(z)
    z=z+[i+p for i in z]+[i+2*p for i in z]
    for i in range(len(z)//3):
        a,b=z[i+1]-z[i],z[i+2]-z[i+1]
        assert min(a,b)>=2
        if max(a,b)<=D and a+b<p:
            assert R[a,b]%p==0
            hits.append((p,z[i],a,b))
print('264 primes, roots, short triples, sample',num,zeros,len(hits),hits[:10])
