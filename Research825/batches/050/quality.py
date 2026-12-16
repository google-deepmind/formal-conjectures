"""ID 304. Test equality without using numerical logarithms."""
from math import gcd, prod

limit=4000
rad=[1]*(limit+1)
for p in range(2,limit+1):
    if rad[p]==1:
        for i in range(p,limit+1,p):
            rad[i]*=p

dups=[]
hits=0
for c in range(2,limit+1):
    seen={}
    for a in range(1,c//2+1):
        b=c-a
        if gcd(a,c)!=1:
            continue
        r=rad[a]*rad[b]*rad[c]
        assert r%2==0
        if r>=c:
            continue
        hits+=1
        if r in seen:
            dups.append((c,r,seen[r],a))
        seen[r]=a
assert dups==[(3773,2310,128,648)]
assert 3773**20>2310**21
print('304 unordered hits and exact equal (c,R) through',limit,hits,dups)

def oddpart(m):
    return m//(m&-m)

# n=2k. For epsilon 1/D verify a sufficient inequality using integers.
assert 8**5>3**9
for D in (10,100,1000):
    certified=[]
    for k in range(1,2*D+1):
        exponent=2+(k&-k).bit_length()-1
        c=3**(2*k)
        assert (c-1)//oddpart(c-1)==2**(exponent+1)
        if 2**(D*exponent)>3**(D+2*k):
            certified.append(k)
        elif 2*k%4==0 and 5*(k//2)<=D:
            raise AssertionError('missing a guaranteed hit')
    print('304 certified distinct quality levels at epsilon 1/',D,len(certified))

# Distinct levels, four certified prime valuations of 9^k - 1.
def valuation(n,p):
    e=0
    while n%p==0:
        n//=p
        e+=1
    return e

def divisor(k):
    m=2**(2+valuation(k,2))
    for p,d in [(5,2),(7,3),(11,5)]:
        if k%d==0:
            m*=p**(valuation(k,p)+(p==11))
    return m

for k in range(1,501):
    v=9**k-1
    assert divisor(k)==prod(p**max(0,valuation(v,p)-1)
                                                for p in (2,5,7,11))
for D in (10,100,1000):
    print('304 four-prime levels through 2D',D,
          sum(divisor(k)**D>3**(D+2*k) for k in range(1,2*D+1)))
# E(log m) = log(8) + log(5)/8 + log(7)/18 + 11 log(11)/50
# Clear the denominators with upward rounding in E(log m) > (1+2*0.8272)log(3).
assert 8**9000*5**1125*7**500*11**1980>3**23890
