"""353. Rational bounds on the multiplicity-sensitive variance for chi_4."""
from fractions import Fraction as Q
from math import isqrt
P=10**14
def unit(u,v):
    # 1 <= u/v <= 2. atanh series with argument <= 1/3.
    a,b=u-v,u+v
    assert 0<=3*a<=b
    x,y=a,b
    lower=0
    for j in range(16):
        lower+=2*P*x//((2*j+1)*y)
        x*=a*a
        y*=b*b
    tail=2*P*x*9//(33*y*8)+1
    return lower,lower+16+tail
lo,hi=unit(2,1)
def log(u,v=1):
    m=(u//v).bit_length()-1
    x,y=unit(u,v<<m)
    return x+m*lo,y+m*hi

N=8191
upper=sum(log(n)[1]//n+1 if n%4==3 else -(log(n)[0]//n)
          for n in range(3,N+1,2))
gamma=sum(P//n for n in range(1,2049))-log(2048)[1]-P//2048-1
# pi > 3.14159 via Machin's formula and alternating truncation
assert 16*sum(Q((-1)**i,(2*i+1)*5**(2*i+1)) for i in range(6))-Q(4,239)>Q(314159,100000)
W=Q(log(400000,314159)[1]-gamma,P)+Q(8*100000*upper,314159*P)
assert W<Q(16,100) and hi*10<7*P
# sum_{j>=0} 2/(128*2^j)*(1.05+0.35*(7+j))
tail=Q(2,128)*(2*Q(21,20)+16*Q(7,20))
V=Q(21,4)*Q(16,100)+Q(21,40)*tail
assert V<Q(91,100)
print('353 W upper rounded up at 10^9, V upper, lead liminf lower',
      int(W*10**9)+1,V,1/(1+V))

cap=1000000
s=bytearray([1])*(cap+1)
for p in range(2,isqrt(cap)+1):
    if s[p]:
        s[p*p::p]=bytes((cap-p*p)//p+1)
counts=[0,0,0]
a=0
first=None
for n in range(1,cap+1):
    if n>=3 and s[n]:
        a+=1 if n%4==3 else -1
    if a<0 and first is None:
        first=n
    counts[(a>0)-(a<0)+1]+=P//n
assert first==26861
print('353 first loss, lower, upper scaled by 10^9 at',cap,first,
      counts[2]*10**9//log(cap)[1],(counts[2]+cap)*10**9//log(cap)[0]+1)
