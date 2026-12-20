"""ID 579. Integer certificates for a mixed-degree family."""
from math import gcd, isqrt, prod

def prime(v):
    return v>=2 and all(v%d for d in range(2,isqrt(v)+1))

def fs(n):
    return (n,2*n+1,n*n+n+1)

a,u = 91,1
left,right = fs(a),fs(a+u)
assert gcd(prod(left),prod(right)) == 1
assert all(v > 1 and not prime(v) for v in left+right)
for v,lead,p in zip(left,(1,2,1),(7,61,3)):
    assert prime(p) and lead*u%p and v%p==0 and v%(p*p)
print(579,'endpoint certificates',left,right)
for k in (1,2,3):
    hits = [n for n in range(100) if all(map(prime,fs(a+u*n**k)))]
    print(579,'power',k,'hits below 100',hits)
    assert hits == {1:[40,82],2:[],3:[58]}[k]
# Admissibility can be lost when substituting squares naively.
assert all(any((n+h)%3==0 for h in (0,2)) for n in (0,1))
assert all((2+h)%3 for h in (0,2))
E=(2,3,4)
assert all(prime(91+10**k) for k in E)
# X+a translated through powers, u=1. Fix a=7 mod 49 for the norm.
a,M=7,49
p=101
witness={}
for j in range(1,30):
    for k in E:
        while not prime(p): p+=1
        a+=M*(((-a-j**k)*pow(M,-1,p))%p)
        M*=p
        witness[j,k]=p
        p+=1
a+=M
assert a%49==7 and a>7 and gcd(a,a+1)==1
for (j,k),p in witness.items():
    assert 1<p<a+j**k and (a+j**k)%p==0
print(579,'common prefix',30,'powers',E,'shift digits',len(str(a)))
