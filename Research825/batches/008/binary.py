"""Binary Sidon graph searches, local ID 044. Pure Python 3."""
from itertools import combinations_with_replacement
from collections import Counter


def tests(m,b,quadratic=False):
    """Enumerate graphs f with f(0)=0. Flipping output bits preserves Sidon."""
    # Increasing cardinality ensures proper subsets precede each input.
    domain=sorted(range(1 << m), key=lambda x: (bin(x).count("1"), x))
    f={0:0}
    seen=set()
    counts=Counter()
    witness=None
    def step():
        nonlocal witness
        n=len(f)
        counts[n]+=1
        if n==len(domain):
            witness=tuple(f[i] for i in range(n))
            # Independent check of sums (OR, AND) including diagonals.
            words=[(x<<b)|f[x] for x in domain]
            assert len({(x|y,x&y) for x,y in combinations_with_replacement(words,2)})==n*(n+1)//2
            return
        x=domain[n]
        ys=range(1<<b)
        if quadratic and bin(x).count("1")>=3:
            # XOR over all subsets is the coefficient of the monomial x.
            y=0
            a=(x-1)&x
            while a:
                y^=f[a]
                a=(a-1)&x
            ys=[y]
        for y in ys:
            # A signed difference is encoded by its positive and negative masks.
            # For fixed x, all new input differences are distinct up to sign.
            fresh=[]
            for u,v in f.items():
                p=((x&~u)<<b)|(y&~v)
                q=((u&~x)<<b)|(v&~y)
                key=(p,q) if p<q else (q,p)
                if key in seen: break
                fresh.append(key)
            else:
                f[x]=y
                seen.update(fresh)
                step()
                seen.difference_update(fresh)
                del f[x]
    step()
    return counts[len(domain)],witness,sum(counts.values())


if __name__=="__main__":
    for m,b,quad in [(2,1,True),(3,2,True),(3,2,False),(4,2,False)]:
        count,ex,nodes=tests(m,b,quad)
        assert count=={(2,1,True):5,(3,2,True):672,(3,2,False):1824,(4,2,False):0}[m,b,quad]
        print("binary m,b,quadratic,count,example,nodes",m,b,quad,count,ex,nodes)
