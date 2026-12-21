"""Bound the denominators of any rational Gamma(1/n), for ALL integer n>=2."""
from math import comb,lcm
from fractions import Fraction as Q
M=60
D=10**22
def ceildiv(x,y):return -((-x)//y)
def floor(x):return x.numerator//x.denominator
def ceil(x):return -floor(-x)
def lower_upper(x):return floor(x*D),ceil(x*D)

# Euler-transformed eta. The binomial sum is a moment of (1-x)^j.
L=lcm(*range(1,M+1))
weights=[sum(comb(j,i)*2**(M-1-j) for j in range(i,M))*(-1)**i for i in range(M)]
Z={}
for k in range(2,M+1):
    num=sum(w*(L//i)**k for i,w in enumerate(weights,1))
    eta=Q(num,2**M*L**k)
    f=Q(2**(k-1),2**(k-1)-1)
    Z[k]=(floor(eta*f*D),ceil((eta+Q(1,2**M))*f*D))
    assert D<=Z[k][0]<=Z[k][1]<=2*D
# Gamma(2)=1, splitting out log(1+t) before passing to t=1.
log2=sum(Q(1,j*2**j) for j in range(1,M+1))
lo,hi=lower_upper(1-log2)
lo-=ceildiv(D,2**M)
for k,(a,b) in Z.items():
    c,d=(a-D,b-D) if k%2==0 else (D-b,D-a)
    lo+=c//k
    hi+=ceildiv(d,k)
lo-=ceildiv(D,2**M)
assert 0<lo<hi<D
print(644,'gamma in',lo,hi,'units 10^-22')
def delta(n):
    # g = -n log Gamma(1+1/n), alternating series through even M.
    a,b=lo,hi
    power=1
    for k in range(2,M+1):
        power*=n
        x,y=Z[k]
        u,v=(-y,-x) if k%2==0 else (x,y)
        a+=u//(k*power)
        b+=ceildiv(v,k*power)
    b+=ceildiv(2*D,(M+1)*power*n)
    assert 0<a<=b<D
    # n(1-exp(-g/n)), through term 18, then bound term 19.
    x,y=p,q=a,b
    for j in range(2,20):
        p,q=p*a//(j*n*D),ceildiv(q*b,j*n*D)
        if j==19:y+=q
        elif j%2:x+=p;y+=q
        else:x-=q;y-=p
    return x,y
H=100
N=6000
def verify(a,b):
    assert 0<a<=b<D
    for q in range(1,H+1):
        assert a*q//D+1>b*q//D and a*q%D!=0
closest=(D,None,None)
for n in range(2,N):
    a,b=delta(n)
    verify(a,b)
    # Strictly bracket by adjacent multiples of 1/q, including endpoints.
    closest=min(closest,min((min(a*q%D,D-b*q%D),n,q) for q in range(1,H+1)))
verify(lo-ceildiv(3*D,2*N),hi)
print(644,'checked n=2..5999, tail n>=6000, q<=100; minimum prefix gap for q*delta in scaled units',closest)
