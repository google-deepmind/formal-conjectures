"""Second Hardy-Littlewood: a short witness problem, not an actual violation."""
from bisect import bisect_right
from math import isqrt

B=1_000_000
s=bytearray([1])*(B+1)
s[0:2]=bytes(2)
for q in range(2,isqrt(B)+1):
    if s[q]:
        s[q*q::q]=bytes(1+(B-q*q)//q)
P=[q for q in range(B+1) if s[q]]
def pi(x):
    assert 0<=x<=B
    return bisect_right(P,x)

# Start with two reflected copies of the primes through 10000.
L=P[:pi(10000)]
H=[-p for p in L[::-1]]+L
for q in P:
    if q>len(H): break
    c=[0]*q
    for h in H: c[h%q]+=1
    if min(c)>0:
        r=c.index(min(c))
        H=[h for h in H if h%q!=r]
print('452 initial size, width, pi(width)',len(H),H[-1]-H[0]+1,pi(H[-1]-H[0]+1))
# Shortest violating subblock. A gap between the outer primes >0,
# inclusive length <= p_m-1 is necessary and sufficient.
best=None
for j,r in enumerate(H):
    for i in range(j):
        w=r-H[i]+1
        m=j-i+1
        if w<P[m-1] and (best is None or w<best[0]):
            best=w,i,j
w,i,j=best
H=[z-H[i] for z in H[i:j+1]]
m=len(H)
assert m==pi(w)+1
print('452 shortest width, size, left and right indices',w,m,i,j)
a,M=0,1
forced=0
for q in P:
    if q>m:break
    missing=set(range(q))-set(h%q for h in H)
    assert missing
    if len(missing)==1:
        r,=missing
        a+=M*(((-r-a)*pow(M,-1,q))%q)
        M*=q
        forced+=1
assert 10000<a<M
assert all(any(not s[u+h] for h in H) for u in range(1,m+1))
print('452 uniquely forced primes, residue, modulus',forced,a,M)
# A prime >m excludes one congruence class of every shift.
cap=1<<20
alive=bytearray([1])*cap
for q in P:
    if q<=m:continue
    if q>10000:break
    inv=pow(M,-1,q)
    for r in {((-a-h)*inv)%q for h in H}:
        alive[r::q]=bytes(1+(cap-1-r)//q)
    if not any(alive):break
assert not any(alive)
assert a+cap*M > 10**242
print('452 first shifts eliminated, last prime, lower bound digits',cap,q,len(str(a+cap*M)))
# Check independent actual prime blocks in the original statement.
seen=0
for block_length in range(2,501):
    seen+=len(P)-block_length
    assert min(b-a+1 for a,b in zip(P[1:],P[block_length:]))>=P[block_length-1]
print('452 actual consecutive blocks of sizes 2 to 500',seen)
# Stronger CRT exclusion. Branch only on the smallest allowed residue sets.
# This is separate from the previous sieve.
from math import prod
rules = []
for q in P:
    if q>m:break
    if M%q:
        miss = set(range(q)) - {(-h)%q for h in H}
        assert len(miss)>1
        rules.append((len(miss),q,miss))
rules.sort()
cut=15
bound=M*prod(q for _,q,_ in rules[:cut])
print("452 branching",[(b,q) for b,q,_ in rules[:cut]])
print("452 bound",bound)
calls=[0]*(cut+1)
def lift(j,x,step):
    assert 0<=x<step
    calls[j]+=1
    if j==cut:
        assert step==bound
        assert any(x%q not in miss for _,q,miss in rules[cut:])
        return
    _,q,miss=rules[j]
    inv=pow(step,-1,q)
    for r in sorted(miss):
        t=(r-x)*inv%q
        lift(j+1,x+t*step,step*q)
lift(0,a,M)
assert calls[-1]==prod(b for b,_,_ in rules[:cut])
print("452 CRT leaves",calls[-1],"lower bound digits",len(str(bound)))
assert bound>2*10**278
