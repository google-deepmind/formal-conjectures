"""ID 394. Integer certificate for a lower bound on the rank of ICARM 4239.
Short x-coordinates transformed from https://elliptic-rank.icarm.cloud/curve/4239
Elkies, Klagsbrun and Li. Acknowledgment to ICARM and NSF grant DMS 2425401.
"""
from math import gcd,isqrt
a=-28623928991398919165500467001947502452240040593445344054331428726899413
b=1636638097022027963025086119463360482368875730889253334875693440181143871885452358966522018914326964558817
A=1296*a-27
B=46656*b-3888*a+54
disc=4*A**3+27*B**2
assert disc and gcd(A,B)==3**3*5**2*11**2
X=[
-622263097714291135209933379892833605,
2455746536128168486328837018894343075,
-5549377822717393480225754196740331125,
-546232022600667017181436613439276405,
2301400730129659888083144580948021131,
-6333129234603861379811561221367543925,
-3360592825273734906303596783859437301,
20655148475247921258694139057891915595,
6480250300000731204567851252444376555,
5771570270876880554349983733212416395,
6767959237990840641331252882052020875,
2398212457227366368751520548198494475,
184264473050407273617365108886060330,
-5192729874693662299782463793465570445,
4576606625462341892481126606726852555,
4618697628016892888072903056926383931,
2111571390729290589237456110905670955,
9528065596868348121741543819650414475,
1759533783681386294053250870681305419,
-1683053601185156140174299846818973045,
2275644806531114474411111899424243595,
5398746489590382949417710465521548875,
-6582766833477261960481808085392916405,
982067153040806002421293186313159595,
5495272624295561455301641970816484555,
-5594832279849870607932815722472605389,
-4914409510067381052735873532315360821,
-805709001373712663214213204712067301,
2194878514321320716433406030513214475,
274765918366395770571037637441430411,
837285163810136215935333133055359755,
-5452922540273510923043344000962160245
]

def f(x):
    return x**3+A*x+B
assert len(set(X))==len(X)==32
P=[(x,isqrt(f(x))) for x in X]
for x,y in P:
    assert y*y==f(x) and y!=0

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def add(P,Q,p):
    if P is None:
        return Q
    if Q is None:
        return P
    x,y=P
    u,v=Q
    if x==u:
        if (v+y)%p==0:
            return None
        assert P==Q
        h=(3*x*x+A)*pow(2*y,-1,p)
    else:
        h=(v-y)*pow(u-x,-1,p)
    h%=p
    t=(h*h-x-u)%p
    return t,(h*(x-t)-y)%p

def mul(k,P,p):
    R=None
    while k:
        if k%2:
            R=add(R,P,p)
        P=add(P,P,p)
        k//=2
    return R

pivots={}
chosen=[]
odd=None
for p in range(5,5000):
    if not prime(p) or disc%p==0:
        continue
    sq={x*x%p for x in range(1,p)}
    r=[f(x)%p for x in range(p)]
    N=1+2*sum(v in sq for v in r)+r.count(0)
    if N%2 and odd is None:
        assert 0 not in r
        odd=(p,N)
    if N%4!=2:
        continue
    assert r.count(0)==1
    T=(r.index(0),0)
    row=0
    for i,(x,y) in enumerate(P):
        val=mul(N//2,(x%p,y%p),p)
        assert val is None or val==T
        row|=int(val is not None)<<i
    original=row
    while row:
        pivot=row.bit_length()-1
        if pivot not in pivots:
            pivots[pivot]=row
            chosen.append((p,N,original))
            break
        row^=pivots[pivot]
    if len(pivots)==len(X) and odd:
        break
assert len(pivots)==32 and odd
print('394 A B',A,B)
print('394 odd order, rank lower bound, primes',odd,len(pivots),[p for p,_,_ in chosen])
# Fraction-free integer elimination, independent cross-check of parity.
D=[[r>>i&1 for i in range(len(P))] for _,_,r in chosen]
prev=sign=1
for i in range(len(P)-1):
    j=next(j for j in range(i,len(P)) if D[j][i])
    if i!=j:
        D[i],D[j]=D[j],D[i]
        sign=-sign
    for j in range(i+1,len(P)):
        for t in range(i+1,len(P)):
            v=D[i][i]*D[j][t]-D[j][i]*D[i][t]
            assert v%prev==0
            D[j][t]=v//prev
    prev=D[i][i]
det=sign*D[-1][-1]
assert det%2==1
print('394 integer determinant',det)
