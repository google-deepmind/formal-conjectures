"""ID 402. Elkies E28. Local rank test and cubic factor-base census."""
from collections import Counter
from math import gcd,isqrt

a = -20067762415575526585033208209338542750930230312178956502
b = 34481611795030556467032985690390720374855944359319180361266008296291939448732243429
# Elkies' abscissae in T = 4*x via ICARM #11 and Bhavik Mehta's data/curve011.txt.
T = [
    -8496600365017524293168549852,
    9338039464138807027539018148,
    -6686944216249476255516154652,
    8556521040556626665971928548,
    6138827057868482895541909348,
    -10924317951502708133366300252,
    11102905067378286598821834148,
    5977542917308755830167335268,
    7473752914483549434036261028,
    8035780435302975099466170148,
    9393442163672100678606531748,
    -5888336028361924697880034652,
    11696514430832244853453155748,
    21499975564264247573175738148,
    6838763072933418093336034228,
    9803816045414372576290380748,
    11877018837094236669858699748,
    10847659739766770405331531748,
    80314344311987418115113315748,
    8632329800962939097271242788,
    8018581832988236089612899748,
    11902997803791985059788365348,
    -8409961870745140600589391452,
    1246332719660252139608778148,
    11095724033367460925775087268,
    8626324752575073637453845548,
    15465321999489650035262636548,
    8923473159094304095114714948,
]
def F(t):
    return t**3-3*t*t+(16*a+8)*t+64*b+16

C,D = (16*a+5)//9,F(1)//27
def G(x):
    return x**3+C*x+D

disc = -4*C**3-27*D**2
delta = disc*3**6//256
assert disc*3**6 == 256*delta
assert all(F(3*x+1)==27*G(x) for x in range(4))
assert gcd(delta,9-24*(2*a+1))==27
assert delta==(2**15*3**6*5**6*7**4*11**2*13**4*17**5*19**3*48463*20650099*
 315574902691581877528345013999136728634663121*
 376018840263193489397987439236873583997122096511452343225772113000611087671413)

def lower(primes):
    for t in T:
        v = isqrt(F(t))
        assert v*v == F(t) and t%4==v%4==0
        x = t//4
        y = (v//4-x-1)//2
        assert y*y+x*y+y==x**3-x*x+a*x+b
    noroot,rows = 0,{}
    for p in primes:
        if delta%p==0:
            continue
        roots = [r for r in range(p) if F(r)%p==0]
        if not roots and not noroot:
            noroot = p
        for r in roots:
            if any((t-r)%p==0 for t in T):
                continue
            row = sum(1<<j for j,t in enumerate(T) if pow(t-r,(p-1)//2,p)==p-1)
            while row:
                j = row.bit_length()-1
                if j not in rows:
                    rows[j]=row
                    break
                row ^= rows[j]
        if noroot and len(rows)==len(T):
            break
    assert noroot and len(rows)==len(T)==28
    print("rootless prime, pivots, last prime",noroot,len(rows),p)

def local(p):
    # Number of degree-one primes above p, and whether p splits completely.
    if disc%p==0:
        u,v = disc,0
        while u%p==0:
            u //= p
            v += 1
        assert sum(G(i)%p==0 for i in range(p))==2
        if v%2:
            return 2
        assert p>2
        return 3 if pow(u,(p-1)//2,p)==1 else 1
    if pow(disc,(p-1)//2,p)!=1:
        return 1
    # Even permutation: identity iff x^p=x modulo G, otherwise a 3-cycle.
    c,d = C%p,D%p
    def times(U,V):
        x,y,z = U
        r,s,t = V
        top = z*t
        nxt = y*t+z*s
        return ((x*r-d*nxt)%p,(x*s+y*r-c*nxt-d*top)%p,(x*t+y*s+z*r-c*top)%p)
    mon = h = (0,1,0)
    for bit in bin(p)[3:]:
        h = times(h,h)
        if bit=='1':
            h = times(h,mon)
    return 3 if h==mon else 0

def main():
    N = 1202639
    table = bytearray([1])*(N+1)
    for i in range(2,isqrt(N)+1):
        if table[i]:
            table[i*i::i]=bytes((N-i*i)//i+1)
    primes=[p for p in range(2,N+1) if table[p]]
    lower(primes)
    assert all(G(x)%3==0 for x in range(3)) and disc%3
    A0,B0,C0,D0 = (64023127168000,10309553525987840512490787747,
                   -3858878002265332645698861066081585182608,
                   -69043295714402138353376748510210837676894689434302674)
    disc0 = B0*B0*C0*C0-4*A0*C0**3-4*B0**3*D0-27*A0*A0*D0*D0+18*A0*B0*C0*D0
    assert disc == A0**2*disc0
    cnt = Counter()
    base = 0
    for p in primes:
        r = local(p)
        if p<300 and disc%p:
            assert r==sum(G(i)%p==0 for i in range(p))
        if p<300 or disc%p==0:
            projective = int(A0%p==0)+sum(((A0*i+B0)*i*i+C0*i+D0)%p==0 for i in range(p))
            assert r==projective, (p,r,projective)
        cnt[r]+=1
        if p<=200439:
            base += r
    assert base==18063
    assert cnt=={0:31208,1:46395,2:4,3:15514}
    print("degree-one through 200439",base)
    print("degree-one counts",sorted(cnt.items()),"total",sum(k*v for k,v in cnt.items()))

if __name__=="__main__":
    main()
