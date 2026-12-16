"""ID 083. Exact binary smooth thresholds and joint quadratic obstructions."""
from math import gcd


def sieve(limit):
    largest = [1]*(limit+1)
    for p in range(2,limit+1):
        if largest[p]==1:
            for j in range(p,limit+1,p):
                largest[j]=p
    return largest


def coverage(P,y):
    # The coefficient at n counts ordered positive pairs. Each coefficient
    # is below len(P), so a fixed-width base prevents any carries.
    width = (len(P).bit_length()+7)//8
    block = bytearray(width*len(P))
    for j in range(1,len(P)):
        block[width*j] = int(P[j]<=y)
    x = int.from_bytes(block,'little')
    raw = (x*x).to_bytes(2*len(block),'little')
    return [int.from_bytes(raw[i:i+width],'little') for i in range(0,len(block),width)]


def obstruction(primes,y):
    seen = {}
    for p in primes:
        if p>y:
            signature = tuple(r for r in primes if r<=y and pow(r,(p-1)//2,p)!=1)
            if signature:
                seen.setdefault(signature,[]).append(p)
    return min((p*q,p,q,t) for t,R in seen.items()
               for p in R for q in R if p%4==1 and q%4==3)


def main():
    N = 120000
    P = sieve(N)
    primes = [p for p in range(2,2000) if P[p]==p]
    for y in (5,7,11,13,17,19,23,29,31):
        C = coverage(P,y)
        for n in range(2,401):
            assert C[n]==sum(max(P[a],P[n-a])<=y for a in range(1,n))
        n,p,q,t = obstruction(primes,y)
        assert n<=N and C[n]==0 and gcd(n,2)==1
        assert all(max(P[a],P[n-a])>y for a in range(1,n))
        for r in primes:
            if r>y:
                break
            assert pow(r,(p-1)//2,p)*pow(r,(q-1)//2,q)%n in (1, (p-1)*(q-1))
        missing = [n for n in range(2,N+1) if C[n]==0]
        print("083 y, missing through 120000, first, joint obstruction p q, common nonresidues",
              y,len(missing),missing[0],p,q,t)
    for n in (71,119,551,1679,118271):
        optimum,a = min((max(P[a],P[n-a]),a) for a in range(1,n))
        print("083 n, least threshold, pair",n,optimum,a,n-a)


if __name__ == '__main__':
    main()
