"""ID 127. Arithmetic and monomial tests for the spectral truncation proof."""
from itertools import permutations
from math import lcm


def divisors(n):
    return [k for k in range(1,n+1,2) if n%k==0]


def orders(maxdim):
    out=[{1}]
    div=[[]]+[divisors(2**k-1) for k in range(1,maxdim+1)]
    for d in range(1,maxdim+1):
        possible={lcm(r,s) for k in range(1,d+1)
                  for r in div[k] for s in out[d-k]}
        assert max(possible)==2**d-1
        out.append(possible)
    return out


def perm_order(b):
    ans=1
    for i in range(len(b)):
        j=b[i]
        t=1
        while j!=i:
            t+=1
            j=b[j]
        ans=lcm(ans,t)
    return ans


def monomial(m,exponents):
    # A has diagonal entries zeta_m**a. B sends the jth basis vector to b[j].
    assert sorted(exponents)==sorted(2*a%m for a in exponents)
    trials=blocked=0
    for b in permutations(range(len(exponents))):
        L=perm_order(b)
        if L%2==0:
            continue
        trials+=1
        keep=[exponents[k]==2*exponents[j]%m for j,k in enumerate(b)]
        moved=0
        lost=0
        for i,a in enumerate(exponents):
            survives=True
            j=i
            for _ in range(L):
                survives &= keep[j]
                j=b[j]
            assert j==i
            if pow(2,L,m)*a%m!=a:
                moved+=1
                assert not survives
            lost+=not survives
        assert moved<=lost<=L*keep.count(False)
        blocked+=moved>0
    print('127 modulus, dimension, odd order permutations, obstructed',m,len(exponents),trials,blocked)


if __name__=='__main__':
    for d,O in enumerate(orders(12)[1:],1):
        relevant=0
        for M in sorted(O-{1}):
            p=divisors(M)[1]
            for L in O:
                if L>1 and divisors(L)[1]<p:
                    continue
                assert pow(2,L,M)!=1
                relevant+=1
        print('127 dimension, possible orders, least-prime tests',d,len(O),relevant)
    monomial(3,[0,1,2,1,2])
    monomial(5,[0,1,2,4,3])
    monomial(7,[0,1,2,4,3,6,5])
    monomial(9,[0,1,2,4,8,7,5])
