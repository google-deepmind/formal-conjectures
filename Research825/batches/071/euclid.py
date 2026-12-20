from math import isqrt,gcd,prod
def prime(x):
    return x>=2 and all(x%k for k in range(2,isqrt(x)+1))
ps=[i for i in range(2,50001) if prime(i)]
E=[2]
P=1
for p in ps[:500]:
    P*=p
    E.append(P+1)
print('exhaustive prime indices through 10',[n for n in range(11) if prime(E[n])])
print('first shared divisor at each gap')
for h in range(1,7):
    G=[gcd(E[i],E[i+h]) for i in range(len(E)-h)]
    assert all(g==gcd(E[i],prod(ps[i:i+h])-1) for i,g in enumerate(G))
    if h==1: assert set(G)=={1}
    print(h,next(((i,g) for i,g in enumerate(G) if g>1),None))
covered=set()
for q in ps:
    r=1
    for n,p in enumerate(ps[:500],1):
        if p>=q: break
        r=r*p%q
        if r==q-1 and q<E[n]:
            assert E[n]%q==0
            covered.add(n)
print('indices certified composite through 500 with witnesses <=50000',len(covered))
assert gcd(E[7],E[17])%277==0
print('shared prime 277 at 7 and 17')
