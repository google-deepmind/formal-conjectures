"""ID 180. Integer audit of two-level Weyl intensity constraints."""
from itertools import combinations_with_replacement
from math import comb


def main():
    k=[j for j in range(1,29) if j*(j-1)%55==0]
    assert k==[1,11]
    assert [3**i%7 for i in range(1,7)]==[3,2,6,4,5,1]
    total=diagonal=all_tests=0
    for tup in combinations_with_replacement(range(7),11):
        c=[tup.count(j) for j in range(7)]
        total+=1
        if sum(x*x for x in c)!=25:
            continue
        diagonal+=1
        if all(sum(x*c[(j+h)%7] for j,x in enumerate(c))==16
               for h in range(1,7)):
            all_tests+=1
    assert total==comb(17,6) and not all_tests
    print("180 profiles, diagonal passes, full passes",total,diagonal,all_tests)
    # a=(s+55)/(56s), b=(s-1)/(56s) with s^2=57
    assert 55**2>57>1
    assert 55-55==0 and 1+55==56
    assert 57-1==56
    # (a^2+55 b^2) and (2ab+54b^2) over common denominator 56^2*57
    assert 57+55**2+55*(57+1)==2*56**2
    assert 2*55-2*55==0
    assert 2*(57-55)+54*(57+1)==56**2
    assert 2*(55-1)-54*2==0
    print("180 one-peak autocorrelation identities passed")


if __name__=="__main__":
    main()
