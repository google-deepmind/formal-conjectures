"""ID 089. Exact integer tests for real gaps, short windows and frequency counts."""
from math import gcd, isqrt

def census(N):
    present=bytearray(N+1)
    for a in range(isqrt(N)+1):
        for b in range(min(a,isqrt(N-a*a))+1):
            present[a*a+b*b]=1
    prev=bad=count=0
    worst=(0,0)
    for n,yes in enumerate(present):
        if not yes or not n:
            continue
        count+=1
        g=n-prev
        if n>=N//2:
            bad+=((10*g)**4>n)
            if g>worst[0]:
                worst=(g,n)
        prev=n
    assert present[N]
    print('089 right endpoint cutoff, positive sums, failing gaps in upper half, widest (length,end)', N,count,bad,worst)

def windows(R,Q,J):
    # Only use a=R^2-j. Each n=a^2+b^2 covers the closed interval [n,n+R/10].
    X=R**4
    m=X+Q*R
    events=[]
    for j in range(J,2*J):
        a=R**2-j
        for b in range(isqrt(X-R//10-a*a-1)+1,isqrt(m-a*a)+1):
            n=a*a+b*b
            lo,hi=max(10*X,10*n),min(10*m,10*n+R)
            if lo<hi:
                events.extend([(lo,1),(hi,-1)])
    covered=hits=s=0
    pos=10*X
    for t,sign in sorted(events):
        if s>0:
            covered+=t-pos
        hits+=s*(t-pos)
        s+=sign
        pos=t
    assert s==0 and 0<=covered<=10*Q*R
    print('089 R,Q,J, covered tenths, total tenths, integrated hits in tenths',R,Q,J,covered,10*Q*R,hits)

def resonance(J,T,D,a,b):
    # |h^2(l+theta)-k^2(j+theta)| <= D with theta=a/b.
    total=cap=0
    for h in range(1,T+1):
        for k in range(1,T+1):
            g=gcd(h,k)
            bound=(1+2*D//(g*g))*(1+(J-1)*g*g//max(h,k)**2)
            matches=0
            for j in range(J,2*J):
                c=k*k*(b*j+a)-h*h*a
                top=(c+D*b)//(b*h*h)
                low=-((D*b-c)//(b*h*h))
                matches+=max(0,min(top,2*J-1)-max(low,J)+1)
                if J<=16:
                    assert max(0,min(top,2*J-1)-max(low,J)+1)==sum(
                        abs(h*h*(b*l+a)-k*k*(b*j+a))<=D*b for l in range(J,2*J))
            assert matches<=bound
            total+=matches
            cap+=bound
    print('089 J,T,D,theta numerator and denominator, near pairs, cap',J,T,D,a,b,total,cap)

if __name__=='__main__':
    census(10**6)
    census(10**7)
    for t in (2,3,4):
        windows(2**(6*t),2**(3*t),2**(2*t))
    for J,T,D in [(16,8,2),(64,16,4),(256,32,8)]:
        for a,b in [(0,1),(1,2),(37,71)]:
            resonance(J,T,D,a,b)
