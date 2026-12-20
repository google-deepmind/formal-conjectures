"""Two-ended extensions. Jensen Table 2 and Jensen-Guttmann Table 1."""
from collections import Counter

def endpoint(m):
    # The integer coding x+(2m+3)y is injective even on the next-step box.
    dirs = (1,-1,2*m+3,-2*m-3)
    seen = {0}
    H = Counter()
    def visit(x, n):
        if not n:
            left = set(dirs)-seen
            right = {x+s for s in dirs}-seen
            H[len(left),len(right),len(left & right)] += 1
            return
        for s in dirs:
            y = x+s
            if y not in seen:
                seen.add(y)
                visit(y,n-1)
                seen.remove(y)
    visit(0,m)
    return H

C=[1,4,12,36,100,284,780,2172,5916,16268,44100,120292,324932,881500,2374444]
P={4:1,6:2,8:7,10:28,12:124,14:588}
for n in range(4,15):
    H=endpoint(n-2)
    assert sum(H.values())==C[n-2]
    assert all(H[a,b,t]==H[b,a,t] for a,b,t in H)
    assert sum(b*k for (a,b,t),k in H.items())==C[n-1]
    closed=sum(t*k for (a,b,t),k in H.items())
    assert closed==2*n*P.get(n,0)
    defect=sum((3-a)*(3-b)*k for (a,b,t),k in H.items())
    assert C[n]==6*C[n-1]-9*C[n-2]+defect-closed
    assert 0<=defect<=3*(3*C[n-2]-C[n-1])
    print(586,n,'closed',closed,'paired defects',defect,'count',C[n])
A=3847327231644550282490410907667972
B=10194710293557466193787900071923676
p=49360379260931646965916677280
lo,hi=6*B-9*A-160*p,3*B-160*p
lo+=(4-lo)%8
hi-=(hi-4)%8
assert 0<lo<hi and lo%8==hi%8==4
print(586,'conditional range',lo,hi,'candidates',(hi-lo)//8+1)

# k steps strictly into the right half-plane. Record the free-end contacts.
def half(k):
    dirs=(1,-1,100,-100)
    seen={0}
    H=Counter()
    bridges=[0]*(k+1)
    def visit(z,j,m):
        x=(z+50)%100-50
        if x==m:bridges[j]+=1
        if j==k:
            H[sum(z+s in seen for s in dirs)-1]+=1
            return
        for s in dirs:
            v=z+s
            if (v+50)%100-50>0 and v not in seen:
                seen.add(v)
                visit(v,j+1,max(m,(v+50)%100-50))
                seen.remove(v)
    visit(0,0,0)
    return H,bridges

k=15
H,bridge=half(k)
I=[0]
for j in range(1,k+1):
    I.append(bridge[j]-sum(I[i]*bridge[j-i] for i in range(1,j)))
    assert I[-1]>=0
T=[1]
for j in range(1,79-2*(k+1)):
    T.append(sum(I[i]*T[j-i] for i in range(1,min(k,j)+1)))
assert T[:k+1]==bridge
S=sum(t*v for t,v in H.items())
K=sum(H.values())
gain=4*T[-1]*S**2
loss=4*T[-1]*S*(3*K-S)
assert gain%8==loss%8==0 and lo+gain<hi-loss
print(586,H,bridge,T[-1],gain,loss,'sharpened',lo+gain,hi-loss)
for k in range(1,5):
    H,bridge=half(k)
    for j in range(1,min(k,12-2*(k+1))+1):
        m=j+2*(k+1)
        full=endpoint(m)
        for t in H:
            for u in H:
                assert sum(v for (a,b,_),v in full.items() if (3-a,3-b)==(t,u))>=4*bridge[j]*H[t]*H[u]
print(586,'two-tail embeddings checked')
