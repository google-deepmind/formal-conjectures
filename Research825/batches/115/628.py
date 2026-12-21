"""Sharpness for extending fixed block colourings by palette permutations."""
from itertools import combinations, permutations
from collections import Counter
from math import comb, factorial

def check(vertices, edges, degree, palette):
    assert set(vertices)==set(range(len(vertices)))
    assert all(0<=c<palette for c in vertices.values())
    used={v:{c} for v,c in vertices.items()}
    for (x,y),c in edges.items():
        assert x<y and vertices[x]!=vertices[y] and 0<=c<palette
        for z in (x,y):
            assert c not in used[z]
            used[z].add(c)
    assert all(len(s)==degree+1 for s in used.values())

def block(d,balanced):
    inv2=(d+1)//2
    vertices={x:(x%d if balanced else x//d) for x in range(2*d)}
    edges={(i,d+j):((i+j)*inv2%d if balanced else 1+(j-i)%d)
           for i in range(d) for j in range(d) if i!=j}
    check(vertices,edges,d-1,d+1)
    return vertices,edges

def count(d):
    left,_=block(d,False)
    right,_=block(d,True)
    P=range(d+1)
    hist=Counter()
    for chosen in combinations(range(2*d),d):
        first=set(chosen)
        # Match the first d vertices of the left block to "first".
        forbidden=[{right[x] for x in right if (x in first)==(i==0)} for i in (0,1)]
        choices=sum(a not in forbidden[0] and b not in forbidden[1]
                    for a,b in permutations(P,2))
        a=len([i for i in range(d) if i in first and i+d in first])
        assert choices==a*(a+2)
        hist[choices*factorial(d-1)]+=1
    assert hist[0]==2**d and sum(hist.values())==comb(2*d,d)
    print(628,d,sorted(hist.items()))

    # Identity cut is obstructed for the first colouring. Change the
    # left colouring to the balanced one and rotate its labels.
    if d<=7:
        assert not any(all(perm[left[i]]!=right[i] for i in right)
                       for perm in permutations(P))
    for k in right:
        images=[d,d]
        images[left[k]]=right[k]
        assert all(images[left[i]]!=right[i] for i in right if i!=k)
    shift=lambda k:(k+1)%d
    vertices={i:shift(right[i]) for i in right}
    vertices.update({2*d+i:c for i,c in right.items()})
    _,E=block(d,True)
    edges={e:shift(c) for e,c in E.items()}
    edges.update({(2*d+i,2*d+j):c for (i,j),c in E.items()})
    edges.update({(i,2*d+i):d for i in right})
    check(vertices,edges,d,d+1)
    assert len(edges)==2*d*d

for d in (3,5,7,9):count(d)
