"""345. Cover a triangle of curvature pairs by modular obstructions."""
from math import isqrt,prod

def table(p):
    roots=[[] for _ in range(p)]
    for t in range(p):
        roots[t*t%p].append(t)
    allow=[0]*p
    inv2=(p+1)//2
    for y in range(p):
        for X in range(p):
            sets=[roots[(y*y+2*i*X+i*i)%p] for i in (-2,-1,1,2)]
            if not all(sets): continue
            L,l,r,R=sets
            mask=0
            for u in L:
                for v in R:
                    mask|=1<<((y-(u+v)*inv2)%p)
            for u in l:
                for v in r:
                    allow[(y-(u+v)*inv2)%p]|=mask
    return allow

N=25000
P=[7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157]
tables=[]
for p in P:
    assert all(p%d for d in range(2,isqrt(p)+1))
    v=table(p)
    repeat=((1<<(p*(10*N//p+1)))-1)//((1<<p)-1)
    tables.append([m*repeat for m in v])
alive=[0]*len(P)
examples=[]
for a in range(1,N+1):
    b=(1<<(10*a+1))-(1<<(4*a+1))
    for j,p in enumerate(P):
        b &= tables[j][a%p]
        if not b: break
        if j in (3,7,11,15,19,21,25,29,33):
            alive[j]+=b.bit_count()
    if b: examples.append((a,(b&-b).bit_length()-1))
print('345 bound, pair count, survivors after 4/8/12/16/20/22/26/30/34 moduli',N,3*N*(N+1),[alive[j] for j in (3,7,11,15,19,21,25,29,33)])
assert not examples and alive[29]==0 and alive[25]==17
for k,l in [(15,26),(26,28),(28,29)]:
    assert 16*(k-1)**2*(2*k-1)*10000**2>l*k**3*10001**2
assert 28**2*57>211**2
print("345 strict lower bound on oriented start",211*(N+1)**2-2)
