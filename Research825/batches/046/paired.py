"""ID 281. Exhaustive signed-support audit, and the sharp majority threshold."""
from itertools import combinations
from collections import Counter

def audit(n):
    stats=Counter()
    for marks in combinations(range(2*n),n):
        bits=sum(1<<j for j in marks)
        yes=bits&((1<<n)-1)
        no=bits>>n
        holes=((1<<n)-1)^(yes|no)
        both=yes&no
        assert holes.bit_count()==both.bit_count()
        stats["balanced"]+=1
        # S already includes the probe. Witness tokens are typed.
        for S in range(1,1<<n):
            inside=(yes&S)|((no&S)<<n)
            outside=(both&~S)<<(2*n)
            tokens=inside|outside
            m=S.bit_count()
            omitted=(holes&~S).bit_count()
            assert tokens.bit_count()==m+omitted
            if omitted==0:
                stats["valid"]+=1
                assert (tokens&((1<<n)-1))==yes&S
                # With m true tokens, the only m-subset is their full set.
            elif yes&S:
                stats["bad"]+=1
                # A probe YES bit can now be either included or withheld.
                probe=(yes&S)&-(yes&S)
                for wants in (False,True):
                    chosen=probe if wants else 0
                    available=tokens^probe
                    while chosen.bit_count()<m:
                        x=available&-available
                        assert x
                        chosen|=x
                        available^=x
                    assert chosen&~tokens==0 and bool(chosen&probe)==wants
    return stats

if __name__=="__main__":
    print("four strings",audit(4))
    print("eight strings",audit(8))
    # Three bits of payload and eight duplicates per payload.
    baseline=0xFF00FFFF00FF0000
    def read(w):
        return sum((((w>>(8*i))&255).bit_count()>4)<<i for i in range(8))
    count=0
    for d in range(4):
        for errors in combinations(range(64),d):
            assert read(baseline^sum(1<<e for e in errors))==read(baseline)
            count+=1
    assert read(baseline^(15<<16))!=read(baseline)
    print("error sets corrected",count,"four flips can tie")
