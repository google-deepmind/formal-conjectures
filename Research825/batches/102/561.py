from math import gcd,isqrt
from itertools import combinations
def sq(x): return isqrt(x)**2==x

def divisors_square(a):
    f=[1]
    p=2
    while p*p<=a:
        if a%p==0:
            e=0
            while a%p==0:
                a//=p
                e+=2
            f=[d*p**i for d in f for i in range(e+1)]
        p+=1
    if a>1:f=[d*t for d in f for t in (1,a,a*a)]
    return f

def legs(a):
    out=set()
    for u in divisors_square(a):
        v=a*a//u
        if u<=v and (u-v)%2==0:
            out.update([(v-u)//2,(u-v)//2])
    return sorted(out)

B=10000
N=H=K=J=0
for a in range(1,B+1):
    L=legs(a)
    if a<=100:assert L==[j for j in range(-a*a//2,a*a//2+1) if sq(j*j+a*a)]
    for c,b in combinations(L,2):
        N+=1
        d=b-c
        if d%12 or gcd(a,b,d)!=1:continue
        H+=1
        for t in (a+d,a-d):
            K+=1
            if sq(b*b+t*t):
                J+=1
                assert not sq(c*c+t*t),(a,b,c,t)
print(561,B,N,H,K,J)
