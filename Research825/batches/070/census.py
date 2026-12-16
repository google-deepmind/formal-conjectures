"""ID 402, second count via KSW's homogeneous cubic and polynomial gcds."""
from math import isqrt
from twentyeight import local

A,B,C,D = (64023127168000,10309553525987840512490787747,
           -3858878002265332645698861066081585182608,
           -69043295714402138353376748510210837676894689434302674)

def reduce_poly(u,f,p):
    while u and u[-1]==0:
        u.pop()
    while len(u)>=len(f):
        h=u[-1]*pow(f[-1],-1,p)%p
        for j,c in enumerate(reversed(f)):
            u[-1-j]=(u[-1-j]-h*c)%p
        while u and u[-1]==0:
            u.pop()
    return u

def projective(p):
    if A%p==0:
        return 1+sum(((B*x+C)*x+D)%p==0 for x in range(p))
    inv=pow(A,-1,p)
    a,b,c=(k*inv%p for k in (D,C,B))
    # Ascending coefficients. Reduce t^4 by t times the cubic relation.
    f=[a,b,c,1]
    x,y,z=1,0,0
    for bit in bin(p)[2:]:
        u,v,w=x*x,2*x*y,y*y+2*x*z
        j=z*z
        k=2*y*z-c*j
        x,y,z=(u-a*k)%p,(v-a*j-b*k)%p,(w-b*j-c*k)%p
        if bit=='1':
            x,y,z=(-a*z)%p,(x-b*z)%p,(y-c*z)%p
    g=reduce_poly([x,(y-1)%p,z],f,p)
    while g:
        f,g=g,reduce_poly(f,g,p)
    return len(f)-1

N=1202639
table=bytearray(N+1)
total=0
for p in range(2,N+1):
    if table[p]:
        continue
    if p<=isqrt(N):
        table[p*p::p]=bytes([1])*((N-p*p)//p+1)
    count=projective(p)
    assert count==local(p), (p,count,local(p))
    total+=count
assert total==92945
print('402 KSW projective roots, matched at all primes through',N,total)
