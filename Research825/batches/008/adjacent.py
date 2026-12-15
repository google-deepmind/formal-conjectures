"""Maximum simultaneous Sidon size in the standard interval at m and m+1."""
from itertools import combinations_with_replacement
from math import isqrt


def maximum(m):
    upper=(1+isqrt(4*m-3))//2
    # A positive integer difference d uses two residues in each modulus.
    masks=[0]
    for d in range(1,m):
        mask=(1<<d)|(1<<(m-d))|(1<<(m+d))|(1<<(2*m+1-d))
        masks.append(mask if mask.bit_count()==4 else None)
    best=(0,)
    def visit(A,options,used):
        nonlocal best
        if len(A)>len(best):
            best=A
        while options and len(A)+len(options)>len(best) and len(best)<upper:
            x,additional=options.pop()
            new=used|additional
            candidates=[]
            for y,old in options:
                if new & old:
                    continue
                pair=masks[y-x]
                if pair is not None and not (pair & (new | old)):
                    candidates.append((y,old | pair))
            visit(A+(x,),candidates,new)
    visit((0,),[(x,masks[x]) for x in reversed(range(1,m)) if masks[x] is not None],0)
    for n in (m,m+1):
        assert len({(x+y)%n for x,y in combinations_with_replacement(best,2)})==len(best)*(len(best)+1)//2
    return best


if __name__=="__main__":
    assert __debug__
    for m in (7,13,21,31,43,57,73):
        A=maximum(m)
        print(m,m+1,len(A),A,flush=True)
        if m<=31:
            from itertools import combinations
            def valid(X,n):
                return len({(i+j)%n for i,j in combinations_with_replacement(X,2)})==len(X)*(len(X)+1)//2
            assert not any(valid((0,)+s,m) and valid((0,)+s,m+1)
                           for s in combinations(range(1,m),len(A)))
