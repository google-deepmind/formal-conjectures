from math import gcd,isqrt
def count(n,q,a):
    return [i for i in range(n) if isqrt(q*i+a)**2==q*i+a]
sq={x*x%5 for x in range(5)}
assert sq=={0,1,4}
assert all(sum((q*i+a)%5 in sq for i in range(6))<=4 for q in range(1,5) for a in range(5))
for n,q,a in [(6,120,49),(7,8,1),(9,120,1)]:
    w=count(n,q,a)
    assert gcd(q,a)==1 and q!=24 and len(w)==len(count(n,24,1))
    print(577,n,q,a,w)
    assert len(w)==max(len(count(n,24,x)) for x in range(1,24*n*n+1))
