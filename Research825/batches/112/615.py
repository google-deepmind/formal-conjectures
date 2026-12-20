"""Necessary conditions for a prime-order permutation of a Steiner design."""
from math import comb as C
from functools import lru_cache
from collections import Counter
from sympy import primerange
def admiss(t,k,n):
    return all(C(n-i,t-i)%C(k-i,t-i)==0 for i in range(t))
@lru_cache(None)
def screen(t,p,c,f):
    n=f+c*p
    k=t+1
    # A[j] counts blocks meeting the fixed points in exactly j.
    A=[0]*(k+1)
    if f>=t:
        if f==t or not admiss(t,k,f):return 1
        A[k]=C(f,t)//k
    for j in range(t,-1,-1):
        A[j]=C(f,j)*(C(n-j,t-j)//(k-j))-sum(C(h,j)*A[h] for h in range(j+1,k+1))
        if not 0<=A[j]<=C(f,j)*C(n-f,k-j):return 2
    for j in range(k+1):
        i,r=divmod(k-j,p)
        if j==0 and r==0:
            if A[0]%p>C(c,i):return 3
            continue
        F=0
        if not r and i<=c and j-1<=f:
            if f<j or not admiss(j-1,j,f):return 4
            F=C(c,i)*(C(f,j-1)//j)
        if F>A[j] or (A[j]-F)%p:return 5
    return 0
def test(t,n,p,c):
    f=n-p*c
    x=screen(t,p,c,f)
    if x:return x
    for i in range(min(c,t//p)+1):
        for j in range(min(f,t-i*p-1)+1):
            if screen(t-i*p-j,p,c-i,f-j):return 6
    return 0
A=[(t,k,n) for t in range(6,10) for n in range(t+2,200) for k in range(t+1,n) if admiss(t,k,n)]
print(615,len(A),sorted(Counter(t for t,k,n in A).items()))
for t in range(6,10):
    stats=Counter()
    for u,k,n in A:
        if t!=u or k!=t+1:continue
        ok=[]
        for p in primerange(2,n+1):
            for c in range(1,n//p+1):
                x=test(t,n,p,c)
                stats[x]+=1
                if x in (3,6):print(615,"diagnostic",t,n,p,c,n-p*c,x)
                if x==0:ok.append((p,c,n-p*c))
        if n<=25:print(615,t,n,ok)
    print(615,t,sum(stats.values()),sorted(stats.items()))
