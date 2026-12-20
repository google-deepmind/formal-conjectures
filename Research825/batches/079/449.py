"""Hall's strong exponent. Run with Python 3 and assertions enabled."""
from math import isqrt
def inspect(x,y):
    m=isqrt(x)
    m+=int(x>m*m+m)
    h=x-m*m
    D=y*y-x**3
    B=8*m**4+12*m*m*h+3*h*h
    q=8*m*y-B
    r=h**3*(8*m*m+9*h)
    assert -m<=h<=m and 64*m*m*D==q*(8*m*y+B)+r
    if m>=16 and D and 3*abs(h)**3<=m*m:
        assert B>=7*m**4 and 2*abs(r)<=B
        if q: assert 128*m*m*abs(D)>=B
        else: assert 3*h*h>=8*m and 64*abs(D)>=7*abs(h)**3
        assert 100*D*D>x
        return 1, int(q==0)
    return 0,0
best=(1,1)
a=b=count=0
for x in range(1,1_000_001):
    y=isqrt(x**3)
    if y*y==x**3: # exclude the equality itself
        assert isqrt(x)**2==x
        continue
    for z in [y,y+1]:
        count+=1
        D=z*z-x**3
        w,e=inspect(x,z)
        a+=w
        b+=e
        if x*best[1]**2>best[0]*D*D:
            best=x,D
print('449 candidates, in window, zero q, best (x, signed gap)',count,a,b,best)
x=5853886516781223
y=447884928428402042307918
assert x**3-y**2==1641843
assert 1641843**2*10**12 < 21459**2*x
print('449 Elkies example in window',inspect(x,y)[0])
# q=0 in an infinite parametric subfamily within the window.
for t in range(3,102):
    m=24*t**2
    for h in [-8*t,8*t]:
        y=m**3+3*m*h//2+1
        assert 8*m*y==8*m**4+12*m*m*h+3*h*h
        assert inspect(m*m+h,y)==(1,1)
print('449 exact center hits in the window',198)
