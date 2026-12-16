"""342. Odd segmented sieve for symmetric witnesses, indexing starts at zero."""
from math import isqrt
from hashlib import sha256
N=20000
B=(N+3)**2
small=bytearray([1])*(isqrt(B)+1)
small[:2]=bytes(2)
for d in range(2,isqrt(B)+1):
    if small[d] and d*d<len(small):
        small[d*d::d]=bytes((len(small)-1-d*d)//d+1)
ps=[i for i in range(3,N+1,2) if small[i]]
base=[i for i in range(3,len(small),2) if small[i]]
assert [x for x in range(5,9) if small[x]]==[5,7]
# Closed segment boundaries chosen to contain each complete shell.
exceptions=[]
peak=(0,0)
digest=sha256()
total=0
for i in range(0,len(ps),32):
    group=ps[i:i+32]
    lo=group[0]**2
    hi=(group[-1]+2)**2
    flags=bytearray([1])*((hi-lo)//2+1)
    for r in base:
        if r*r>hi:
            break
        f=max(r*r,((lo+r-1)//r)*r)
        if f%2==0:
            f+=r
        j=(f-lo)//2
        if j<len(flags):
            flags[j::r]=bytes((len(flags)-1-j)//r+1)
    def prime(t):
        assert lo<=t<=hi and t%2==1
        return flags[(t-lo)//2]
    for p in group:
        m=p+1
        c=(m*m-1-lo)//2
        hs=[2*j+1 for j,(a,b) in enumerate(zip(flags[c:c-m+1:-1],flags[c+1:c+m])) if a and b]
        if len(hs)<2:
            four=[z for z in range(p*p+2,(p+2)**2,2) if prime(z)][:4]
            assert len(four)==4
            exceptions.append((p,hs,four))
        else:
            peak=max(peak,(hs[1],p))
        total+=len(hs)
        digest.update((str((p,hs))+'\n').encode())
print('342 endpoints, count, total pairs, max second offset with p',ps[0],ps[-1],len(ps),total,peak)
print('342 exceptions',exceptions)
print('342 offset digest',digest.hexdigest())
assert total==280412 and peak==(2355,15907)
assert [p for p,_,_ in exceptions]==[3,7,23,61,127]
# CRT model: H=13, r=17, p+1 is 4 modulo 17.
from math import prod
H=13
P=prod(p for p in range(2,H+1) if small[p])
for k in range(1,1000):
    p=P*k-1
    if (p+1)%17==4 and all(p%d for d in range(2,isqrt(p)+1)):
        break
else:
    raise AssertionError
for t in range(-H,H+1):
    d=2 if t==0 else p if t==-1 else 17 if t==1 else next(j for j in range(2,abs(t)+1) if t%j==0)
    v=(p+1)**2+t
    assert 1<d<v and v%d==0
print('342 central composite example',p,H)
