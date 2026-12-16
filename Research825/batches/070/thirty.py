"""ID 400. Rank witnesses from ICARM 273, Claude, Levent Alpöge and Ava Howell.
https://elliptic-rank.icarm.cloud/curve/273
Acknowledgment to ICARM and NSF grant DMS 2425401.
"""
from fractions import Fraction as Q
from math import isqrt
a=-201769035260418549083594900060734240952308696994802735114305555
b=1151107939141058565733479426024323225135665982951300586808823640527729578307228357301072889377
c4=1-48*a
c6=-1+72*a-864*b
delta=-46714661255308767314567688733841531918983356002159772613256840842851650254036518701100578342601553513579222272710220496887616034526983492843954090554197033638137245037791044053017600000000
assert c4**3-c6**2==1728*delta and delta<0
A=-27*c4
B=-54*c6
disc=4*A**3+27*B**2
assert -16*disc==6**12*delta
source=[
"-4761204159891138283979053265906",
"-14158422539541566469588779426546",
"-11522667358396562420423130332066",
"-204839531927226269712122049566",
"3899324051227528532535432912094",
"149851368287976334870008075289384",
"240440240734591134232325971191694",
"58446054919170749975942104376446/9",
"25642661602146479458845459929344",
"25720885078613923889202869994094",
"4956414590296956229584100339596814",
"725964821994104294477684670330094",
"20802191136944676997135829374",
"79052318332408565020526148386446/9",
"-11232245340662775388535509780886",
"8362456338772815315335239525614",
"2011658715643038193607509024534",
"5027695440284894460797358334207726/529",
"24649144267565165528439068441554",
"-12211389420609043025008816968566",
"7798692390172953821075781106768126/1369",
"87157992815740534253438806045216/9",
"30786757706172245427369935940751/4",
"245309280348041323814668746104926/25",
"-343878076324392159036619356326",
"544211807917340289404451270094",
"20286216384652039303944170492166526/9409",
"-25558163204018019740775243468600589874/1760929",
"4546264873863829383537112534021848799606/398521369",
"1709164065046406773620054102684586/169"
]
X=[36*Q(x)+3 for x in source]
def f(x):
    return x**3+A*x+B
def mod(x,p):
    return x.numerator*pow(x.denominator,-1,p)%p
P=[]
for x in X:
    z=f(x)
    y=Q(isqrt(z.numerator),isqrt(z.denominator))
    assert y*y==z and y
    u=(x-3)/36
    v=(y/108-u)/2
    assert v*v+u*v==u**3+a*u+b
    P.append((x,y))
assert len(set(X))==len(X)==30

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

def det(D):
    D=[r[:] for r in D]
    prev=sign=1
    n=len(D)
    for i in range(n-1):
        j=next(j for j in range(i,n) if D[j][i])
        if i!=j:
            D[i],D[j]=D[j],D[i]
            sign=-sign
        for j in range(i+1,n):
            for t in range(i+1,n):
                v=D[i][i]*D[j][t]-D[j][i]*D[i][t]
                assert v%prev==0
                D[j][t]=v//prev
        prev=D[i][i]
    return sign*D[-1][-1]

def certificate(q):
    basis={}
    rows=[]
    chosen=[]
    avoid=None
    for p in range(5,5000):
        if not prime(p) or p==q or disc%p==0 or any(x.denominator%p==0 for x in X):
            continue
        sq={x*x%p for x in range(1,p)}
        r=[f(x)%p for x in range(p)]
        N=1+2*sum(v in sq for v in r)+r.count(0)
        if N%q:
            if avoid is None:
                avoid=(p,N)
            continue
        if N%(q*q)==0:
            continue
        vals=[mul(N//q,(mod(x,p),mod(y,p)),p) for x,y in P]
        t=next((v for v in vals if v is not None),None)
        if t is None:
            continue
        assert mul(q,t,p) is None
        log={mul(k,t,p):k for k in range(q)}
        row=[log[v] for v in vals]
        # Countercheck. Replacing P_1 by [q]P_1 erases its local column.
        x,y=P[0]
        changed=mul(q,(mod(x,p),mod(y,p)),p)
        assert mul(N//q,changed,p) is None
        u=row[:]
        for j in range(len(P)):
            if u[j]==0:
                continue
            if j in basis:
                u=[(x-u[j]*y)%q for x,y in zip(u,basis[j])]
            else:
                basis[j]=[x*pow(u[j],-1,q)%q for x in u]
                rows.append(row)
                chosen.append(p)
                break
        if len(rows)==len(P) and avoid:
            break
    assert len(rows)==30 and avoid
    d=det(rows)
    assert d%q!=0
    print('400 modulus, rank, first/last prime, torsion check (p,N), det',
          q,len(rows),chosen[0],chosen[-1],avoid,d)

for q in (2,3,5,7,11):
    certificate(q)
