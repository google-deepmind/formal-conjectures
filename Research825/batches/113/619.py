from math import isqrt
for m in range(1,501):
    c={x**3%m for x in range(m)}
    d={(a+b)%m for a in c for b in c}
    assert {(a+b)%m for a in c for b in d}=={a for a in range(m) if m%9 or a%9 not in (4,5)}
def solve(n,H):
    # z and the signed sum x+y, all coordinates bounded by H
    for z in range(-H,H+1):
        a=n-z**3
        if not a:
            yield (0,0,z)
            continue
        for s in range(-2*H,2*H+1):
            if not s or a%s: continue
            t=4*(a//s)-s*s
            if t<0 or t%3: continue
            r=isqrt(t//3)
            if 3*r*r!=t or (s+r)%2 or abs(s)+r>2*H: continue
            x,y=(s+r)//2,(s-r)//2
            assert x**3+y**3+z**3==n
            yield x,y,z
assert list(solve(114,1000))==[]
assert (-1,2,2) in [(y,x,z) for x,y,z in solve(15,2)]
print(619,'moduli 1..500 checked, 114 absent at height <=1000, control 15 found')
