"""234. Exact means of ordered discrete fronts in seven-dimensional boxes."""
from fractions import Fraction as Q
from itertools import combinations
def front(t):
    return Q(t,1+abs(t))
for R in (4,8,16,32,64,128):
    # Six unused axes cancel from every mean.
    rows=[[-1]*(2*R+1)] + [[front(i+j) for i in range(-R,R+1)] for j in range(-3,4)]+[[1]*(2*R+1)]
    means=[Q(sum(row),len(row)) for row in rows]
    assert all(abs(m)<=Q(6,2*R+1) for m in means[1:-1])
    other=[]
    for i,j in combinations(range(len(rows)),2):
        assert all(x<y for x,y in zip(rows[i],rows[j]))
        diff=means[j]-means[i]
        if (i,j)==(0,len(rows)-1):
            assert diff==2
        else:
            assert diff<=1+Q(6,2*R+1)
            other.append(diff)
    print('234 radius, largest non-well-pair mean gap',R,max(other))
