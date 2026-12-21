"""Exact tightness, plus a separate test of the two-layer construction."""
from collections import Counter
def closed(F):
    return all((a|b) in F for a in F for b in F)
def tight(F,n):
    return max(2*sum((x>>i)&1 for x in F) for i in range(n))==len(F)
def dyadic(m):
    return m>0 and (m&(m-1))==0
count=Counter()
for mask in range(1,1<<16):
    F={x for x in range(16) if mask>>x&1}
    if not closed(F):continue
    count['closed']+=1
    H=F|{16|x for x in F}
    assert closed(H) and len(H)==2*len(F)
    assert tight(H,5)==all(2*sum((x>>i)&1 for x in F)<=len(F) for i in range(4))
    if not tight(F,4):continue
    count['tight',len(F)]+=1
    assert dyadic(len(F))
    for T in F:
        if T.bit_count()!=2:continue
        i=T&-T
        E={x for x in F if not x&T}
        assert E=={x^T for x in F if x&T==T}
        B={x^i for x in F if x&T==i}
        C={x^(T^i) for x in F if x&T==T^i}
        assert B<=E and C<=E and len(B)==len(C)
        if all((a&b) in E for a in E for b in E):
            count['pair instances']+=1
            assert dyadic(len(E)) and (B==C==E or not B and not C)
print(648,list(count.items()))
