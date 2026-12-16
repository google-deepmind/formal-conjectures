"""ID 230. Quadratic shifts in three transverse coordinates."""
from itertools import product

def norm2(a):
    return sum(t*t for t in a)

def matvec(a,z):
    return tuple(sum(x*y for x,y in zip(row,z)) for row in a)

points = [(0,0,0)] + [tuple(s*int(i==j) for i in range(3)) for j in range(3) for s in (-1,1)]
passed = trace_free = 0
for a,b,c,d,e,f in product(range(-2,3),repeat=6):
    H = ((a,b,c),(b,d,e),(c,e,f))
    trace = a+d+f
    if trace: continue
    trace_free += 1
    # The affine part cancels from the second differences.
    u = (1,-2,3)
    values = [norm2([x-y for x,y in zip(u,matvec(H,z))]) for z in points]
    for j in range(3):
        assert values[1+2*j]+values[2+2*j]-2*values[0] == 2*norm2(H[j])
    if len(set(values))==1:
        assert not any((a,b,c,d,e,f))
        passed += 1
assert passed==1
print('230 Hessians, trace zero, constant squared slope among trace zero',5**6,trace_free,passed)
