"""ID 388. Exact periodic covariance and dyadic-window checks."""
from fractions import Fraction as Q
from math import gcd, isqrt, lcm

def numerator(d,n):  # 2d times the centered sawtooth
    return d-1-2*(n%d)

checks = 0
for d in range(1,21):
    for e in range(1,21):
        g,period = gcd(d,e),lcm(d,e)
        for h in range(0,21):
            t=h%g
            z=sum(numerator(d,n)*numerator(e,n+h) for n in range(period))
            assert 3*z == period*(g*g-1-6*t*(g-t))
            checks+=1
print('covariance checks',checks)

for K in [16,32,64,128,256]:
    X=K*K
    N=isqrt(2*X+K)
    L=lcm(*range(1,N+1))
    # Exact common-denominator representation of 2 S_floor(sqrt(n))(n).
    scaled=[]
    for n in range(X,2*X+K):
        m=isqrt(n)
        if n==X or n==m*m:
            H=sum(L//d for d in range(1,m+1))
        D=2*sum(n//d for d in range(1,m+1))-m*m
        z=D*L-(2*n+1)*H+(m*m+m)*L
        if n%K==0 or n==m*m:
            assert z==sum((L//d)*numerator(d,n) for d in range(1,m+1))
        scaled.append(abs(z))
    # Maxima over K disjoint blocks and X overlapping windows.
    maxima=[max(scaled[i:i+K]) for i in range(0,X,K)]
    W=sum(max(scaled[i:i+K+1])**2 for i in range(X))
    energy=Q(W,L*L*X*K)
    print('K',K,'max |2S| in [a,a+1), a =',max(maxima)//L,
          'window energy in [b/1000,(b+1)/1000), b =',int(1000*energy))
