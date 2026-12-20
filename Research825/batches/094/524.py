"""ID 524. Rational obstruction to uniform dilation of Keller's quadrilateral."""
from fractions import Fraction as F
from itertools import combinations,product

def unit(t):return ((1-t*t)/(1+t*t),2*t/(1+t*t))
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def diff(a,b):return (a[0]-b[0],a[1]-b[1])
def turn(a,b,c):return cross(diff(b,a),diff(c,a))
def chain(points):
    out=[]
    for p in points:
        while len(out)>1 and turn(out[-2],out[-1],p)<=0:out.pop()
        out.append(p)
    return out[:-1]
def hull(points):
    pts=sorted(set(points))
    return chain(pts)+chain(reversed(pts))
def pairs(H):return zip(H,H[1:]+H[:1])

N=list(map(unit,[F(-631,58),F(-1),F(7,16),F(37,56)]))
h=[F(0),F(0),F(130783,250000),F(446199,1000000)]
V=[]
for i in range(4):
    a,b=N[i-1],N[i]
    d=cross(a,b)
    assert d>0
    v=((h[i-1]*b[1]-h[i]*a[1])/d,(h[i]*a[0]-h[i-1]*b[0])/d)
    assert all(dot(n,v)<=s for n,s in zip(N,h))
    V.append(v)
area=sum(cross(a,b) for a,b in pairs(V))/2
assert area==F(7170601298323360123534337,29109471743520000000000000)
P=[(F(0),F(0))]
for l,t in [(3411,8786),(4618,0),(1971,-7183)]:
    dx,dy=unit(F(t,10000))
    x,y=P[-1]
    P.append((x+dx*l/10000,y+dy*l/10000))
    edge=diff(P[-1],P[-2])
    assert dot(edge,edge)==F(l,10000)**2
assert 3411+4618+1971==10000

D=[]
for I in combinations(range(4),3):
    w=[cross(N[I[j-2]],N[I[j-1]]) for j in range(3)]
    if not all(t>0 for t in w): continue
    for axis in (0,1):assert sum(t*N[i][axis] for i,t in zip(I,w))==0
    s=sum(t*h[i] for i,t in zip(I,w))
    assert s>0
    for points in product(P,repeat=3):
        D.append((sum(t*dot(N[i],p) for i,t,p in zip(I,w,points))/s,
                  sum(t*cross(p,N[i]) for i,t,p in zip(I,w,points))/s))
H=hull(D)
assert len(H)>=3
for a,b in pairs(H):
    assert cross(a,b)>0 and all(turn(a,b,p)>=0 for p in D)
rho2=min(cross(a,b)**2/dot(diff(b,a),diff(b,a)) for a,b in pairs(H))
print('524 support rows',len(D),'hull',len(H),'scale^2 and area floors in 1e-9',
      int(10**9*rho2),int(10**9*area*rho2))
assert rho2>F(10230,10000)**2
assert area*rho2>F(257826028,10**9)>F(6586486847528767067,25548294529600000000)
# An equal-area neighborhood of K
center=(F(1,4),F(1,5))
assert all(dot(n,center)+F(3,20)<=s for n,s in zip(N,h))
assert area*rho2/(1+F(3,10000)/F(3,20))**2>F(25679,100000)

# A matching primal certificate. Work in K, dividing the direct motion by rho.
A,B=min(pairs(H),key=lambda ab:cross(*ab)**2/dot(diff(*ab),diff(*ab)))
dx,dy=diff(B,A)
C,S=dy/cross(A,B),-dx/cross(A,B)
assert (C*C+S*S)*rho2==1
Q=[(C*x-S*y,S*x+C*y) for x,y in P]
support=[s-max(dot(n,p) for p in Q) for n,s in zip(N,h)]
def translations():
    for i,j in combinations(range(4),2):
        a,b=N[i],N[j]
        d=cross(a,b)
        if d:
            yield ((support[i]*b[1]-support[j]*a[1])/d,
                   (a[0]*support[j]-b[0]*support[i])/d)
v=next(v for v in translations() if all(dot(n,v)<=s for n,s in zip(N,support)))
assert all(dot(n,q)+dot(n,v)<=s for n,s in zip(N,h) for q in Q)
print("524 matching upper and lower area",area*rho2)
print("524 inverse-scale rotation and offset",C,S,*v)
assert v==(0,0)
assert area*rho2==F(207211987439263819087252400581056534940041860404661549922386522592154800393,
                    803689171834535598348396983863118000531187753649378697385774572800000000000)

# Orientation-reversing control with strict clearance.
c,s = unit(F(-111,1000))
assert c*c+s*s==1
reflected=[(c*x+s*y+F(3,100),s*x-c*y+F(4587,10000)) for x,y in P]
clearance=min(b-dot(n,p) for n,b in zip(N,h) for p in reflected)
assert clearance>F(12,1000)
delta=F(345,100000)
assert delta<clearance and (1+delta/F(3,20))**2<rho2
print("524 reflected clearance floor in millionths",int(clearance*10**6),
      "certified perturbation",delta)
