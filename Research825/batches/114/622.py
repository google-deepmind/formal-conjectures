"""Sorted streams of unordered positive pairs. Memory O(H)."""
from heapq import heapify, heappop, heappush
from math import gcd
def search(H,k):
    powers=[a**k for a in range(H+1)]
    heap=[(2*powers[a],a,a) for a in range(1,H+1)]
    heapify(heap)
    prev=0
    count=0
    while heap:
        x,a,b=heappop(heap)
        if prev==x:
            return x,pair,(a,b)
        prev,pair=x,(a,b)
        count+=1
        if b<H:
            heappush(heap,(powers[a]+powers[b+1],a,b+1))
    assert count==H*(H+1)//2
    return count
assert search(20,3)==(1729,(1,12),(9,10))
assert search(2000,5)==2001000
print(622,'2001000 fifth-power sums distinct, cubic control 1729')
# Verify the factor split for every primitive input through 150.
def factors(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0: n//=p
        p+=1
    if n>1: yield n
count=0
for b in range(1,151):
    for a in range(1,b+1):
        if gcd(a,b)>1: continue
        s=a+b
        x=a**5+b**5
        C=x//s
        d=gcd(s,5)
        assert s*C==x and gcd(C,s)==d and C%d==0
        assert gcd(C//d,5*s)==1
        assert all(p%5==1 for p in factors(C//d))
        assert x<s**5<=16*x
        count+=1
print(622,count,'primitive factor splits')
