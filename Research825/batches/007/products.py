"""ID 039. Finite tests of the dilation argument. No external packages."""
from itertools import product
from math import isqrt


def mul(a,b):
    x,y,z = a
    X,Y,Z = b
    return (x+X,y+Y,z+Z+x*Y)


def dilate(g):
    x,y,z = g
    return (16*x,16*y,256*z)


def central(n):
    m = isqrt(n)
    q,r = divmod(n,m)
    X,Y = (1,0,0),(0,1,0)
    L,D = (-1,0,0),(0,-1,0)
    return [X]*m+[Y]*q+[L]*(m-r)+[Y]+[L]*r+[D]*(q+1) if r else (
        [X]*m+[Y]*q+[L]*m+[D]*q)


def heisenberg():
    e = (0,0,0)
    for n in range(1,4097):
        w = central(n)
        assert len(w)**2 <= 36*n
        g = e
        for a in w:
            g = mul(g,a)
        assert g == (0,0,n)
    steps = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)]
    ball = {e}
    frontier = {e}
    balls = {0:ball}
    radii = [1,2,4,8,12,16]
    for i in range(1,33):
        frontier = {mul(g,s) for g in frontier for s in steps} - ball
        ball = ball | frontier
        if i in radii or i in [2*r for r in radii] or i in [r//2 for r in radii]:
            balls[i] = ball
    for R in radii:
        A = balls[R]
        half = balls[R//2]
        root = {g for g in A if dilate(g) in balls[2*R]}
        assert root <= half
        inv = [dilate((-x,-y,x*y-z)) for x,y,z in root]
        # Translate a nonempty cell by the inverse dilation of one index.
        biggest = max(sum(mul(h,x) in A for h in inv) for x in A)
        if R <= 4:
            cells = {}
            for a in A:
                da = dilate(a)
                for x in A:
                    y = mul(da,x)
                    cells[y] = cells.get(y,0) + 1
            assert biggest == max(cells.values())
            assert biggest * len(cells) >= len(A)**2
        print('R, ball, largest cell, root in ball, half',R,len(A),
              biggest,len(root),len(half))


def boxes():
    for d in range(1,6):
        X = list(product((-1,1), repeat=d))
        A = list(product((-1,0,1),repeat=d))
        cover = {tuple(x+y for x,y in zip(a,b)) for a in X for b in A}
        assert len(cover) == 5**d
        assert sum(all(abs(8*x) <= 4 for x in a) for a in A) == 1
        for a in A:
            assert sum(all(abs(2*x-y)<=1 for x,y in zip(c,a)) for c in X) <= 1
    print('Box dimensions 1 to 5 passed')


if __name__ == '__main__':
    boxes()
    heisenberg()
