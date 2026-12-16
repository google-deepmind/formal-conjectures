"""ID 401. Elkies and Klagsbrun, 2024. ICARM 12, NSF DMS 2425401.
https://elliptic-rank.icarm.cloud/curve/12 and https://mathoverflow.net/a/478050
"""
from fractions import Fraction as Q
from math import gcd,isqrt,prod

a,b=-27006183241630922218434652145297453784768054621836357954737385,55258058551342376475736699591118191821521067032535079608372404779149413277716173425636721497
T=[4*Q(x) for x in [
    "2891195474228537189458255536634",
    "3402542165322127811451484642234",
    "4298760026558467240422107564794",
    "3728756667770947009884455714554",
    "5991744132052078230511185130234",
    "3236493534632768520540227223034",
    "78226686134991174232380689386234",
    "11492605643548859374635605140234",
    "-5143303362384229804906088118566",
    "443985655575065435281568435002",
    "-979565018904269680752629749766",
    "5184894285212178249566461261834",
    "-4469171023687146502067179612166",
    "3606405835110925482450522970234",
    "16151744576785317732688993162234",
    "3573684355943766387962362869754",
    "-759376049938858166436491644166",
    "-5328058719935886182106003119366",
    "5380268474895377355583039694554",
    "17069233487425098088940203248484",
    "5215432542403430758248050783794",
    "2838942178046024039763692432122",
    "243146882395382015946366404808154/81",
    "2558229016839511149831260080762",
    "2361253942905600810977556672634",
    "2678312077644931683114439906234",
    "3379397084927230910084852603902",
    "3632407730870998917912491355514",
    "2428778263277521959543043930234"
]]
def F(t):
    return t**3+t*t+16*a*t+64*b
def deriv(t):
    return 3*t*t+2*t+16*a

for t in T:
    z=F(t)
    v=Q(isqrt(z.numerator),isqrt(z.denominator))
    assert v*v==z and v
    x=t/4
    y=(v/4-x)/2
    assert y*y+x*y==x**3+a*x+b
assert len(set(T))==len(T)==29

def rank(rows):
    echelon={}
    for row in rows:
        while row:
            bit=row.bit_length()-1
            if bit not in echelon:
                echelon[bit]=row
                break
            row ^= echelon[bit]
    return len(echelon)

c4=1-48*a
c6=-1+72*a-864*b
delta=(c4**3-c6**2)//1728
assert delta<0 and gcd(delta,c4)==1 and 1728*delta==c4**3-c6**2
u,w=16*a,64*b
assert u*u-4*u**3-4*w-27*w*w+18*u*w==256*delta

factors={678146849364709860535420504397393: [2, 42384178085294366283463781524837], 42384178085294366283463781524837: [2, 3, 31, 137, 1549, 241871010697, 2219754890833], 241871010697: [2, 3, 7, 61, 193, 40763], 2219754890833: [2, 3, 71, 2927, 222527], 159788990966780131363155786084695062643236502969: [2, 23, 1031, 1997, 291721, 2649776873, 2955016997, 184652554012711], 2649776873: [2, 331222109], 331222109: [2, 7, 29, 41, 9949], 2955016997: [2, 2297, 321617], 184652554012711: [2, 3, 5, 7, 31, 53, 73, 1889, 3881], 4402149008473369392540402625019227412319473055901: [2, 3, 5, 7, 31, 239, 739, 130356988441, 979007091416396757701203123], 130356988441: [2, 3, 5, 7, 461, 336631], 979007091416396757701203123: [2, 3, 31, 53, 1627, 6782143294831660163], 6782143294831660163: [2, 11, 19899743, 15491619197], 19899743: [2, 29, 11831], 15491619197: [2, 3872904799], 3872904799: [2, 3, 7, 431, 213949]}
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def certify(n):
    if n<=10**6:
        return prime(n)
    v=n-1
    for p in factors[n]:
        assert 1<p<n and v%p==0 and certify(p)
        while v%p==0:
            v//=p
    assert v==1
    return any(pow(b,n-1,n)==1 and all(pow(b,(n-1)//p,n)!=1 for p in factors[n]) for b in range(2,1000))

D={2:19,3:7,5:7,7:4,11:5,13:3,17:4,31:3,41:2,43:2,61:2,233:1,241:2,4139:1,
   678146849364709860535420504397393:1,159788990966780131363155786084695062643236502969:1,
   4402149008473369392540402625019227412319473055901:1}
assert all(certify(p) for p in D)
assert prod(p**e for p,e in D.items())==-delta

rows=[]
no_root=None
for p in range(5,5000):
    if not prime(p) or p in D:
        continue
    roots=[t for t in range(p) if F(t)%p==0]
    if not roots:
        no_root=no_root or p
    for t in roots:
        vals=[(x.numerator-x.denominator*t)*x.denominator%p for x in T]
        if 0 not in vals:
            rows.append(sum((1<<i) for i,v in enumerate(vals) if pow(v,(p-1)//2,p)==p-1))
    if no_root and rank(rows)==29:
        break
assert no_root and rank(rows)==29
print('no root mod',no_root,'last prime',p,'rows',len(rows),'rank',rank(rows))
bad=[]
for p,e in D.items():
    if e%2:
        continue
    m=e//2
    z,=[t for t in range(p**m) if F(t)%p==deriv(t)%p==0 and deriv(t)%p**m==0]
    assert F(z)%p**e==0
    row=0
    for i,x in enumerate(T):
        assert x.denominator%p
        v=sum((x.numerator-z*x.denominator)%p**j==0 for j in range(1,m+1))
        row|=(v%2)<<i
    bad.append(row)
print('even-discriminant parity masks',bad,'rank',rank(bad),'class rank at least',28-rank(bad))
