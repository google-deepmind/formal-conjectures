"""ID 493. Formal monomials in s,t_0,...,t_(n-1),b_n in characteristic p."""
from itertools import product

def test(p,n):
    # Return the monomial s^a v_j^b with v_n=b_n.
    def mon(a,j,b):
        return (a,)+tuple(b if l==j else 0 for l in range(n+1))
    # Frobenius recursion in the polynomial algebra. Every coefficient is one.
    B={mon(0,n,1)}
    for i in reversed(range(n)):
        before=B
        B={tuple(p*e for e in t) for t in before}
        assert mon(1,i,p) not in B
        B.add(mon(1,i,p))
        closed={mon(p**(j-i),j,p**(j-i+1)) for j in range(i,n)}
        assert B==closed|{mon(0,n,p**(n-i))}
        # Recover the two Frobenius coordinates of b_i over {1,s}.
        split=[set(),set()]
        for t in B:
            assert all(e%p==0 for e in t[1:])
            split[t[0]%p].add(tuple(e//p for e in t))
        assert split==[before,{mon(0,i,1)}]
    # The p-monomials of s and all n t's occupy different exponent classes.
    classes={tuple(e%p for e in t)+(0,) for t in product(range(p),repeat=n+1)}
    assert len(classes)==p**(n+1)
    return len(classes)

for p,n in [(2,14),(3,9),(5,6),(7,5)]:
    print("493 prime",p,"depth",n,"independent classes",test(p,n))
