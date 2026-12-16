"""ID 399. Recheck the lower bound for ICARM 302.
Coefficients and abscissae from https://elliptic-rank.icarm.cloud/curve/302
Claude, Levent Alpöge and Ava Howell. ICARM and NSF grant DMS 2425401.
"""
from fractions import Fraction as Q
from math import gcd,isqrt
a=-1284727764113567728281797636015784768866707681415849262157224232063
b=560368321454261339256859338901915312332769858684945406858043869199456710681989058863306170127006181
c4=25-24*(2*a+1)
c6=-125+180*(2*a+1)-216*(4*b+1)
delta=(c4**3-c6**2)//1728
assert delta>0 and gcd(delta,c4)==25
A=-27*c4
B=-54*c6
disc=4*A**3+27*B**2
assert -16*disc==6**12*delta
source=[
"-343746913367434053557936715792581",
"739387066521976456185309925500635",
"794918160232596023344129483097739",
"552229821725543064455253103966115",
"621111741565922967463663441261795",
"672709190481033101277453068263195",
"821399009280840681555588652225649",
"765203485098820658379256355481245",
"5399595603851507511243908479925915",
"752668954339285868300409092384315",
"665267573831105472345147950403835",
"2348702476455858806523697264250795",
"-485301239340016399925702578908055",
"1671562150318197588290891477490065",
"533792265728561313885832952129951",
"8050101189939018648004785213625795/9",
"641126276756517817380587191947425",
"-28607312564278696457116932283279229/25",
"56549444812087071231733196839837255/4",
"1436747523773762064481823443661979",
"-5064387018792502839844249474841045/9",
"487104273264503086273608258117432335/484",
"25599342024506626201702677512314955",
"980266989498097787981788009573917995/961",
"5818507410725525932023407879789875/9",
"19197683320190396803412613672365855/49",
"887913128901643530184527456121547975/841",
"1816718417495680977851120075801270195/1849",
"4528903098191425769774358894938128668457595/3630906049",
"33880100347989327554317013369507240405/52441",
"-11477003798992551861310315487329257523535/8922169"
]
X=[36*Q(x)+15 for x in source]
def f(x):
    return x**3+A*x+B
def mod(x,p):
    return x.numerator*pow(x.denominator,-1,p)%p
P=[]
for x in X:
    z=f(x)
    y=Q(isqrt(z.numerator),isqrt(z.denominator))
    assert y*y==z and y
    u=(x-15)/36
    v=(y/108-u-1)/2
    assert v*v+u*v+v==u**3+u**2+a*u+b
    P.append((x,y))
assert len(set(X))==len(X)==31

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
    if not prime(p) or disc%p==0 or any(x.denominator%p==0 for x in X):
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
        val=mul(N//2,(mod(x,p),mod(y,p)),p)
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
assert len(pivots)==31 and odd
print('399 A B',A,B)
print('399 odd order, rank lower bound, primes',odd,len(pivots),[p for p,_,_ in chosen])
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
print('399 integer determinant',det)

factors={18145679437533309132469: [2, 3, 2437, 3041, 16433, 12416614099], 767028866604834801397681553: [2, 7, 1553, 11437, 7868900052113339], 30580600452196904409276223329355584892025407195996968868775951126238056443210297: [2, 3, 148108011158311, 17912293858961461, 160097207421374061123449693502477950590968478933], 12416614099: [2, 3, 7, 157, 1883017], 7868900052113339: [2, 7, 253109, 2220641263], 148108011158311: [2, 3, 5, 7, 2647, 266443613], 17912293858961461: [2, 3, 5, 7, 43, 131, 2523718487], 160097207421374061123449693502477950590968478933: [2, 3, 13341433951781171760287474458539829215914039911], 1883017: [2, 3, 26153], 2220641263: [2, 3, 7, 41, 83, 5179], 266443613: [2, 19, 83, 42239], 2523718487: [2, 47, 26848069], 13341433951781171760287474458539829215914039911: [2, 3, 5, 29, 31, 311, 2767, 445033, 8819, 11543339, 12688462701605811023], 26848069: [2, 3, 13, 59, 2917], 11543339: [2, 593, 9733], 12688462701605811023: [2, 7, 906318764400415073], 906318764400415073: [2, 7, 23, 67751, 2596506461], 2596506461: [2, 5, 131, 683, 1451]}
# Lucas criterion with all distinct factors of n-1, recursively certified.
def certified(n):
    if n<=10**6:
        return prime(n)
    r=n-1
    for q in factors[n]:
        assert 1<q<n and r%q==0 and certified(q)
        while r%q==0:
            r//=q
    assert r==1
    return any(pow(t,n-1,n)==1 and all(pow(t,(n-1)//q,n)!=1 for q in factors[n])
               for t in range(2,1000))

fac={2:15,3:4,5:4,7:6,11:4,13:5,19:2,23:2,29:3,37:2,41:2,73:2,131:2,167:2,
     7547:1,632881:1,966509:1,18145679437533309132469:1,767028866604834801397681553:1,
     30580600452196904409276223329355584892025407195996968868775951126238056443210297:1}
from math import prod
assert all(certified(t) for t in fac)
assert prod(p**e for p,e in fac.items())==delta
assert A%25==0 and B%25==0 and B%125!=0
aux=[p for p,e in fac.items() if not e%2 and p!=5]
assert len(aux)==10 and all(c4%p for p in aux)
print('399 verified discriminant factors, potential odd-valuation primes',len(fac),aux)
