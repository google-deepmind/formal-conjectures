"""Finite frontier and extension tests. Standard library only."""
from math import isqrt
N=2000000
s=bytearray([1])*(N+1)
s[:2]=bytes(2)
for i in range(2,isqrt(N)+1):
    if s[i]:s[i*i::i]=bytes((N-i*i)//i+1)
P=[i for i in range(N+1) if s[i]]
def diff(a):
    return [abs(x-y) for x,y in zip(a,a[1:])]
a=P
while True:
    a=diff(a)
    k=len(P)-len(a)
    assert a[0]==1
    if max(a[1:])<=2:
        assert set(a[1:])<={0,2}
        break
print('438 primes, cone depth, remaining width, last order',len(P),k,len(a)-1,len(P)-1)
# For an appended gap 2t, update along the right edge of the half-gap triangle.
# Reverse the update on admissible intervals of nonnegative integers.
def preimage(R,h):
    intervals=[]
    for l,r in R:
        if h>=l: intervals.append((max(0,h-r),h-l))
        intervals.append((h+l,h+r))
    out=[]
    for l,r in sorted(intervals):
        if out and l<=out[-1][1]+1: out[-1]=(out[-1][0],max(out[-1][1],r))
        else: out.append((l,r))
    return out
def accepts(edge,t):
    for h in edge:t=abs(t-h)
    return t<=1
edge=[]
holes=0
failures=[]
sufficient=[]
for n in range(2,1001):
    R=[(0,1)]
    z=0
    for bit in reversed(edge):
        if bit>1:break
        z+=bit
    if max(edge,default=0)<=z+1: sufficient.append(n)
    budget=1
    for h in reversed(edge):
        if h>budget:
            failures.append(n)
            break
        budget+=h
    for h in reversed(edge):R=preimage(R,h)
    assert R[-1][1]==sum(edge)+1
    if len(R)>1:holes+=1
    assert all(accepts(edge,t)==any(l<=t<=r for l,r in R) for t in range(24))
    t=(P[n]-P[n-1])//2
    assert accepts(edge,t)
    new=[t]
    for h in edge:new.append(abs(new[-1]-h))
    edge=new
    if n in [10,100,1000]:print('438 prefix size, allowed half gaps incl zero',n,R[:4],len(R))
print('438 prefixes with holes',holes)
print("438 intermediate interval failures",len(failures),failures[:10])
print("438 simpler suffix test succeeds",len(sufficient),"failures",sorted(set(range(2,1001))-set(sufficient))[:10])

# Column bit i in a difference row records the entry whose RIGHT endpoint
# in the original prime list is P[i]. Ignore the exceptional leftmost head.
bits=int(''.join(str(x//2) for x in reversed(a[1:])),2) << (k+1)
counts=[0]*10
width=512
for j in range(width):
    carry=bits
    for b in range(len(counts)):
        counts[b],carry=counts[b]^carry,counts[b]&carry
    assert not carry
    bits=(bits^(bits<<1)) & ((1<<len(P))-1)
    bits &= ~((1<<(k+j+2))-1)
bs=[x.to_bytes((len(P)+7)//8,'little') for x in counts]
def ones(i):
    return sum(((A[i//8]>>(i%8))&1)<<b for b,A in enumerate(bs))
def direct(i):
    # Independent short window, including all inputs of the final difference.
    row=P[i-(k+width-1):i+1]
    for _ in range(k):row=diff(row)
    c=0
    while row:
        assert row[-1] in (0,2)
        c+=row[-1]//2
        row=diff(row)
    return c
for i in [1000,1234,10000,len(P)-1]:
    assert ones(i)==direct(i)
low=min((ones(i),i) for i in range(999,len(P)))
maxhalf=max((y-x)//2 for x,y in zip(P[1:],P[2:]))
print('438 minimum 512-row suffix ones and zero-based endpoint, max half gap',low,maxhalf)
assert low[0]>=maxhalf
