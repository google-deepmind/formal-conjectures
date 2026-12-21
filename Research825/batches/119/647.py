"""Enumerate all nonempty traces above an outside label for a 3-set."""
from collections import Counter
def closed(F):
    return all((a|b) in F for a in F for b in F)
def gaps(F,n):
    return tuple(2*sum((x>>i)&1 for x in F)-len(F) for i in range(n))
def fibres(F):
    D={}
    for x in F:D.setdefault(x>>3,set()).add(x&7)
    return D
if __name__=='__main__':
    hist=Counter()
    for mask in range(128,256):
        F={x for x in range(8) if mask>>x&1}
        if not closed(F):continue
        d=sum(gaps(F,3))
        hist[d]+=1
        assert d>=-1
        assert (d==-1)==any(F=={0,7,i} or F=={0,7,i,j,i|j}
                            for i in [1,2,4] for j in [1,2,4] if i!=j)
    print(647,'trace surplus',sorted(hist.items()))
    F={x for x in range(64) if x&7==7 or (x&7)|(x>>3)==x>>3}
    assert closed(F) and 7 in F
    print(647,'example size',len(F),'gaps',gaps(F,6))
    assert max(gaps(F,6)[:3])<0<min(gaps(F,6)[3:])
    assert sum(sum(gaps(T,3))<0 for T in fibres(F).values())==6
