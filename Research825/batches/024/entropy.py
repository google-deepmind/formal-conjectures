"""ID 123. Continuous dual certificate with exact piecewise cubic data."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb

N=24
R=[49096652230, 49050834894, 48913508951, 48685353114, 48367682709, 47962421544, 47472065418, 46899638776, 46248646095, 45523019628, 44727065164, 43865407348, 42942936016, 41964754833, 40936133259, 39862462590, 38749216446, 37601915664, 36426097123, 35227285609, 34010967527, 32782565159, 31547410114, 30310714639, 29077539882, 27852760756, 26641027865, 25446727638, 24273942560, 23126413747, 22007508275, 20920193437, 19867019575, 18850112407, 17871174995, 16931498684, 16031981849]
H=[1740534878, 1752254471, 1765835009, 1781356775, 1798905708, 1818573539, 1840457922, 1864662539, 1891297178, 1920477794, 1952326546, 1986971805, 2024548150, 2065196319, 2109063121, 2156301304, 2207069336, 2261531107, 2319855514, 2382215911, 2448789399, 2519755928, 2595297194, 2675595301, 2760831168, 2851182662, 2946822449, 3047915534, 3154616511, 3267066503, 3385389818, 3509690341, 3640047701, 3776513253, 3919105971, 4067808269, 4222562037, 4383264468, 4549763566, 4721853889, 4899273272, 5081700657, 5268754633, 5459993022, 5654913603, 5852956099, 6053505516, 6255896889, 6459421436, 6663334076, 6866862224, 7069215685, 7269597456, 7467215178, 7661292928, 7851083019, 8035877479, 8215018825, 8387909817, 8554021866, 8712901836, 8864177030, 9007558226, 9142840709, 9269903331, 9388705719, 9499283821, 9601744039, 9696256259, 9783046101, 9862386685, 9934590296, 10000000000]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def unit(d,j):
    a=[F(1)]
    for k in range(d+1):
        if k!=j:
            a=mul(a,[F(-k,j-k),F(d,j-k)])
    return a

def bern(a):
    d=len(a)-1
    return [sum(a[i]*F(comb(j,i),comb(d,i)) for i in range(j+1)) for j in range(d+1)]
def integral(a):
    return sum(F(v,i+1) for i,v in enumerate(a))

def spline(data):
    return [[sum(F(v,10**10)*w for v,w in zip(data[i:i+4],col))
             for col in zip(*(unit(3,j) for j in range(4)))] for i in range(0,len(data)-1,3)]
rs,hs=spline(R),spline(H)
def logint(s,minval):
    mid=0
    err=0
    for a in s:
        b=bern(a)
        assert min(b)>=minval
        c=(max(b)+min(b))/2
        q=(max(b)-min(b))/(2*c)
        u=[x/c for x in a]
        u[0]-=1
        power=[1]
        z=F(0)
        for i in range(1,17):
            power=mul(power,u)
            z+=(-1)**(i+1)*integral(power)/i
        t=(c-1)/(c+1)
        assert abs(t)<=F(5,7)
        logc=2*sum(t**j/j for j in range(1,241,2))
        mid+=logc+z
        err+=q**17/(17*(1-q))+2*abs(t)**241/(241*(1-t*t))
    return mid/N,err/N

lr,er=logint(rs,F(3,2))
lh,eh=logint(hs,F(1,6))
# Scale x by N*624. Half-cells, 13 interpolation subintervals,
# diagonal crossings by 2, quadrature by 12.
B=624
W=N*B//2
@lru_cache(None)
def ev(h,x):
    s=hs if h else rs
    i=min(abs(x)//B,len(s)-1)
    assert abs(x)<=len(s)*B
    z=F(abs(x)-i*B,B)
    a,b,c,d=s[i]
    return a+z*(b+z*(c+z*d))

quad=[integral(unit(12,i)) for i in range(13)]
basis=[bern(unit(13,i)) for i in range(14)]
def residual(h,x):
    lo=x-W if h else -W
    knots={lo,W}
    for j in range(-N,N+1):
        knots.update([B*j,x+B*j,(x+B*j)//2 if h else -x+B*j])
    cuts=sorted(t for t in knots if lo<=t<=W)
    v=F(0)
    for l,r in zip(cuts,cuts[1:]):
        assert (r-l)%12==0
        for i,w in enumerate(quad):
            t=l+i*((r-l)//12)
            v+=(r-l)*w*ev(0,t)*ev(1,2*t-x if h else x+t)*ev(not h,x-t)
    return v*ev(h,x)/(N*B)+(ev(1,x) if h else 0)-1
def audit(h):
    total=peak=square=0
    for j in range(N*(1+h)):
        vals=[residual(h,j*B//2+i*(B//26)) for i in range(14)]
        coeff=[sum(v*w for v,w in zip(vals,col)) for col in zip(*basis)]
        peak=max(peak,max(map(abs,coeff)))
        total+=sum(coeff)/(14*N)
        square+=sum(x*y*F(comb(13,i)*comb(13,k),27*N*comb(26,i+k))
                    for i,x in enumerate(coeff) for k,y in enumerate(coeff))
    return total,peak,square
e,p,ee=audit(0)
f,q,ff=audit(1)
assert f==e+sum(integral(a) for a in hs)*F(2,N)-1
# F(y)>=y(1+log x)-x. Dual = 3+3+4lr+4lh - int rho -2int h.
L=3+4*lr+4*lh-e-2*(f-e)
err=4*(er+eh)
E=3*p
assert E< F(1,16) and E+q<F(1,6)
gap=80*ee+24*ff
print("row, diagonal, dual, log error, gap",*[float(x) for x in (p,q,L,err,gap)])
assert F("1.9440010225998") < L-err
assert L+err+gap < F("1.9440010226099")
print("123 rational comparisons passed")
