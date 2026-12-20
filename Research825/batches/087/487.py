"""ID 487. Exact extension checks. Standard Python 3."""
from math import isqrt
N=20000
M=N*N//8+3
P=bytearray([1])*M
P[:2]=bytes(2)
for i in range(2,isqrt(M-1)+1):
    if P[i]:P[i*i::i]=bytes((M-1-i*i)//i+1)
qs=[i for i in range(3,N//2,2) if P[i]]
def B(n):return 4 if n%3==1 else 2
def F(n,q,b):
    p=n-2*q
    return q*p*(p*q-6)*(2*p+q-b)
def shifted(x,start):
    for i in range(start,x.bit_length()):
        if x-2**i>=3 and P[x-2**i]:return i
def witness(n,fix):
    for q in qs:
        p=n-2*q
        if p<3:break
        if not P[p]:continue
        if fix:
            if P[p*q-6] and P[2*p+q-B(n)]: return p,q,3,B(n).bit_length()-1
        else:
            b=shifted(2*p+q,1)
            if b is None:continue
            a=shifted(p*q+2,2)
            if a is not None:return p,q,a,b
wins=0
miss=[]
worst=(0,)
for n in range(9,N+1,2):
    if witness(n,True) is None:miss.append(n)
    p,q,a,b=witness(n,False)
    r=2+p*q-2**a
    s=2*p+q-2**b
    assert min(p,q,r,s)>=3 and all(P[x] for x in (p,q,r,s)) and p+2*q==n
    worst=max(worst,(q,n,p,r,s,a,b))
    wins+=1
print("487 odd n through",N-1,"full",wins,"largest first q",worst)
print("487 fixed misses",len(miss),"last",miss[-5:])
count=0
for l in range(2,200):
    if not P[l]:continue
    for n in range(3*l):
        rho=sum(F(n,q,B(n))%l==0 for q in range(l))
        # n even still gives p even at 2.
        if l==2 and n%2==0:continue
        assert rho<l and rho<=5
        count+=1
print("487 local tables",count)
