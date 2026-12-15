"""ID 047. Exact cyclic projection sieve for the possible Lee exception."""
from itertools import combinations, product


def split(n):
    for i in range(n+1):
        for j in range(n+1-i):
            yield i, j, n-i-j


def lifts(s):
    d=len(s)
    m=3*d
    for z in product(range(0,s[0]+1,2),*(split(a) for a in s[1:1+d//2])):
        t=[0]*m
        t[0]=z[0]
        t[d]=t[2*d]=(s[0]-t[0])//2
        for i,triple in enumerate(z[1:],1):
            for j,w in enumerate(triple):
                t[i+j*d]=t[-i-j*d]=w
        assert sum(t)==22
        if sum(v*v for v in t)+t[0]!=486//m+20:
            continue
        if all(sum(t[u]*t[(r-u)%m] for u in range(m))+t[(r*((m+1)//2))%m]==486//m
               for r in range(1,m//2+1)):
            assert [sum(t[i::d]) for i in range(d)]==s
            yield t


def main():
    profiles=[[22]]
    for m,want in [(3,2),(9,3),(27,1),(81,0)]:
        profiles=[t for s in profiles for t in lifts(s)]
        assert len(profiles)==want
        print("Green33 projected modulus and profile count",m,len(profiles))
    for k,q in [(2,3),(3,5),(4,9),(5,13),(6,19)]:
        A=next((0,)+s for s in combinations(range(1,q),k-1)
               if len({(i+j)%q for i in (0,)+s for j in (0,)+s})==q)
        assert k*k<2*q
        print("Green33 small exception",k,q,A)


if __name__=="__main__":
    assert __debug__
    main()
