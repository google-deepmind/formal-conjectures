"""ID 218. Unit radial margin at radius three, using the triangular lattice."""
from itertools import combinations

def sub(a,b):
    return a[0]-b[0], a[1]-b[1]

def norm2(a):
    x,y = a
    return x*x + x*y + y*y

def patterns(points,centers):
    return {mask for z in centers for mask in range(8)
            if all(norm2(sub(p,z))<=4 if (mask>>i)&1 else norm2(sub(p,z))>=16
                   for i,p in enumerate(points))}

# Unit directions separated by 120 degrees in the 60-degree basis.
u = [(1,0),(-1,1),(0,-1)]
points = [(2*x,2*y) for x,y in u]
centers = [(8,0),(0,0)]+[(s*x,s*y) for x,y in u for s in (-2,4)]
assert patterns(points,centers)==set(range(8))

# By translation fix one vertex at zero. The full label forces all
# distances at most 4. Norm squared is >= 3/4 times either coordinate squared.
lattice = [(x,y) for x in range(-4,5) for y in range(-4,5)
           if 0 < norm2((x,y)) <= 16]
steps = [(0,0)]+[p for p in lattice if norm2(p)<=4]
tested = count = 0
for a,b in combinations(lattice,2):
    if norm2(sub(a,b))>16:
        continue
    tested += 1
    tri = [(0,0),a,b]
    # Every center for a nonempty label lies within 2 of an included point.
    choices = {sub(p,z) for p in tri for z in steps}
    choices.add((10,0))
    good = len(patterns(tri,choices))==8
    assert good == (norm2(a)==norm2(b)==norm2(sub(a,b))==12)
    count += good
assert count==6
print('218 exact margin patterns',8,'candidate triangles',tested,'optimal triangles',count)
