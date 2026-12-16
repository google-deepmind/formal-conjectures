"""ID 365. Unnormalized integer Walsh transforms, no sampled probabilities."""
from itertools import combinations

def walsh(v):
    a=list(v)
    h=1
    while h<len(a):
        for i in range(0,len(a),2*h):
            for j in range(i,i+h):
                a[j],a[j+h]=a[j]+a[j+h],a[j]-a[j+h]
        h*=2
    return a

def mul(a,b):
    # Polynomial basis modulo x^7+x+1. Full nonzero power orbit checked below.
    v=0
    while b:
        if b&1:
            v^=a
        b>>=1
        a<<=1
        if a&128:
            a^=131
    return v

q=128
orbit=set()
v=1
for _ in range(q-1):
    orbit.add(v)
    v=mul(v,2)
assert orbit==set(range(1,q)) and v==1
m=16
N=1<<m
B=2
assert q>3*(m-1)*B
mass=[0]*N
for b in range(q):
    powers=[1]
    for _ in range(m-1):
        powers.append(mul(powers[-1],b))
    for a in range(q):
        r=sum(((a&t).bit_count()%2)<<j for j,t in enumerate(powers))
        mass[r]+=1
bias=walsh(mass)
assert bias[0]==q*q and min(bias)>=0 and max(bias[1:])<=(m-1)*q
assert sum(mass)==q*q
print('365 samples, support, max bias numerator over 16384',q*q,
      sum(x>0 for x in mass),max(bias[1:]))

def check(f):
    t=walsh(f)
    L=sum(map(abs,t[1:]))
    sample=sum(a*b for a,b in zip(mass,f))
    assert 3*abs(t[0])>=N
    assert abs(N*sample-q*q*t[0])<=L*max(bias[1:])
    if L<=N*B:
        assert t[0]*sample>0
    return t[0],sample,L

# Every codimension-two affine error set given by two independent masks
# in a fixed batch, including parity of all 16 bits.
masks=[1,2,65535,21845,43690]
for a,b in combinations(masks,2):
    sizes=[0]*4
    for r,h in enumerate(mass):
        sizes[((a&r).bit_count()%2)+2*((b&r).bit_count()%2)]+=h
    assert max(sizes)*2<q*q
assert check([1-2*int(r%4==0) for r in range(N)])[2]==3*N//2
k=(m-2)//2
f=[1-2*int(r%4==0 and (((r>>2)&(r>>(2+k))).bit_count()%2)) for r in range(N)]
mean,samp,L=check(f)
assert L*4*(1<<k)==N*(4*((1<<(2*k))-1)+3*((1<<k)-1))
print('bent-gate mean numerator over N, sample numerator over q², L1 numerator over N',
      mean,samp,L)
# Trap all sampled points. This defeats the sampler outside its promised class.
trap=check([1 if v else -1 for v in mass])
assert trap[0]<0<trap[1] and trap[2]>B*N
print('sampler trap numerators',trap)
tests=0
for s in range(6):
    for Q in combinations(range(16),s):
        v=[1 if r in Q else -1 for r in range(16)]
        t=walsh(v)
        assert 3*t[0]<=-16 and sum(map(abs,t[1:]))**2<=4*s*16**2
        tests+=1
print('small transcript traps',tests)
