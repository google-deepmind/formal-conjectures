"""ID 398. Test rank and prime saturation via finite cyclic images."""
from math import gcd,isqrt
from pathlib import Path
import ast

# Reuse only the three published data literals, no code or local rows.
tree=ast.parse((Path(__file__).parent/'../068/rank.py').read_text())
data={t.targets[0].id:ast.literal_eval(t.value) for t in tree.body
      if isinstance(t,ast.Assign) and isinstance(t.targets[0],ast.Name)
      and t.targets[0].id in ('a','b','X')}
A=1296*data['a']-27
B=46656*data['b']-3888*data['a']+54
D=4*A**3+27*B**2
assert D!=0 and gcd(A,B)==81675==3**3*5**2*11**2
def f(x):
    return x**3+A*x+B
points=[(x,isqrt(f(x))) for x in data['X']]
assert len(points)==len(set(points))==32 and all(y*y==f(x) for x,y in points)

def plus(P,Q,p):
    if P is None or Q is None:
        return Q if P is None else P
    x,y=P
    u,v=Q
    if u==x:
        if (v+y)%p==0:
            return None
        assert y==v
        slope=(3*x*x+A)*pow(y+y,-1,p)%p
    else:
        slope=(y-v)*pow(x-u,-1,p)%p
    z=(slope*slope-x-u)%p
    return z,(slope*(x-z)-y)%p

def mult(P,k,p):
    R=None
    for bit in bin(k)[2:]:
        R=plus(R,R,p)
        if bit=='1':
            R=plus(P,R,p)
    return R

def prime(p):
    return p>=2 and all(p%q for q in range(2,isqrt(p)+1))

targets=[l for l in range(2,32) if prime(l)]
piv={l:{} for l in targets}
rows={l:[] for l in targets}
g=0
for p in range(5,16001):
    if not prime(p) or D%p==0:
        continue
    # Count by Euler's criterion.
    N=p+1
    for x in range(p):
        t=pow(f(x),(p-1)//2,p)
        N += -1 if t==p-1 else t
    g=gcd(g,N)
    for l in targets:
        if len(piv[l])==32 or N%l or N%(l*l)==0:
            continue
        vals=[mult((x%p,y%p),N//l,p) for x,y in points]
        if all(P is None for P in vals):
            continue
        G=next(P for P in vals if P is not None)
        lab={mult(G,i,p):i for i in range(l)}
        assert len(lab)==l and mult(G,l,p) is None
        vec=[lab[P] for P in vals]
        if l==2:
            rows[l].append((p,sum(b<<i for i,b in enumerate(vec))))
        for j in range(32):
            if vec[j]:
                if j in piv[l]:
                    vec=[(v-vec[j]*w)%l for v,w in zip(vec,piv[l][j])]
                else:
                    piv[l][j]=[v*pow(vec[j],-1,l)%l for v in vec]
                    break
    if all(len(piv[l])==32 for l in targets):
        break
print('398 local ranks',[(l,len(piv[l])) for l in targets],'final modulus',p,'order gcd',g)
print('398 binary images including redundant rows',rows[2])
for q,total in [(7,13),(19,27)]:
    assert D%q and 1+sum(f(x)%q==y*y%q for x in range(q) for y in range(q))==total
assert all(len(piv[l])==32 for l in targets)
# Check that the exact finite-field images supply the row list used in Lean.
literal=Path(__file__).with_name('Basis69.lean').read_text().split('def rows : List Nat :=')[1]
assert ast.literal_eval(literal.split(']')[0].strip()+']')==[v for q,v in rows[2]]
