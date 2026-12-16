"""ID 404. Exact projections, block separation and exhaustive decimal tests."""
from collections import defaultdict
from math import gcd, isqrt

def projection(n, q):
    a, b = 10**(n-1)+3, 3*10**(n-1)+1
    counts = {(a%q,b%q): 1}
    for i in range(1,n-1):
        nxt = defaultdict(int)
        u,v = pow(10,i,q),pow(10,n-1-i,q)
        for (x,y),c in counts.items():
            for d in range(10):
                nxt[(x+d*u)%q,(y+d*v)%q] += c
        counts = nxt
    assert sum(counts.values()) == 10**(n-2)
    g = gcd(99,q)
    assert all((y-x*pow(10,n-1,g))%g==0 for x,y in counts)
    return counts

def blocks(q):
    length = len(str(q-1))+2
    inv = pow(10,-1,q)
    total = 0
    for u in range(q):
        for v in range(q):
            a,b = u,v
            for i in range(length):
                x = (a+b)%q
                if 121*min(x,q-x) >= q:
                    break
                a,b = (10*a)%q,(b*inv)%q
            else:
                assert (u+v)%q == (10*u+inv*v)%q == 0
                total += 1
    assert total == gcd(q,99)
    return total

def main():
    for q in (7,9,11,13,21,33,49,77,91,99,117,231,693):
        blocks(q)
        if q > 117:
            continue
        row = projection(24,q)
        assert len(row) == q*q//gcd(q,99)
        count = sum(c for (x,y),c in row.items() if gcd(x*y,q)==1)
        print('404 modulus, cells, unit pairs with multiplicity',q,len(row),count)
    size=10**7
    sieve=bytearray([1])*size
    sieve[0:2]=bytes(2)
    for d in range(2,isqrt(size-1)+1):
        if sieve[d]:
            sieve[d*d::d]=bytes((size-1-d*d)//d+1)
    for n in range(2,8):
        pairs = []
        for i in range(10**(n-2)):
            x=10**(n-1)+10*i+3
            y=int(str(x)[::-1])
            assert y != x and (y-(109 if n%2==0 else 1)*x)%198==0
            if sieve[x] and sieve[y]:
                pairs.append((x,y))
        freq=projection(n,21)
        assert sum(c for (a,b),c in freq.items() if gcd(a*b,21)==1)==sum(
            gcd(x*int(str(x)[::-1]),21)==1 for x in range(10**(n-1)+3,2*10**(n-1),10))
        print('404 digits, emirps 1...3, first',n,len(pairs),pairs[:1])

if __name__ == '__main__':
    main()
