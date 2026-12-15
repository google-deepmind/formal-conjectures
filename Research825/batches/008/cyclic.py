"""ID 042. Exhaust all cyclic cuts, units and deletions with branch pruning."""
from math import gcd, isqrt
from pathlib import Path
import sys
sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'007'))
from sidon import difference_set


def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))


def check(q):
    m=q*q+q+1
    marks,_,_=difference_set(q)
    # Rotations without a wrap change all representatives by the same translation.
    images=set()
    for u in range(1,m):
        if gcd(m,u)==1:
            B=[u*x%m for x in marks]
            for t in B:
                images.add(tuple(sorted((x-t)%m for x in B)))
    for p in (next(x for x in range(m-1,1,-1) if prime(x)),
              next(x for x in range(m+1,2*m) if prime(x))):
        minimum=m
        for A in images:
            D={x-y for x in A for y in A if x!=y}
            assert len(D)==m-1
            r=sum(x+p in D for x in D)
            minimum=min(minimum,r)
        best=()
        for A in sorted(images):
            def visit(prefix,remaining,seen):
                nonlocal best
                if len(prefix)>len(best):
                    best=prefix
                while len(prefix)+len(remaining)>len(best):
                    x,*remaining=remaining
                    new={(x-y)%p for y in prefix}|{(y-x)%p for y in prefix}
                    if len(new)==2*len(prefix) and 0 not in new and not seen & new:
                        visit(prefix+(x,),remaining,new|seen)
            visit((),A,set())
        assert len({(x+y)%p for x in best for y in best if x<=y})==len(best)*(len(best)+1)//2
        print('Singer transfer m, p, cuts, min shifted overlaps, kept, total, witness',
              m,p,len(images),minimum,len(best),q+1,best,flush=True)


if __name__=='__main__':
    for q in (2,3,5,7,11,13,17):
        check(q)
