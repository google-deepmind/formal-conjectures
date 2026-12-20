"""ID 479. Rigorous reduction by the common scale without primes 1 mod 5."""
from math import gcd, isqrt

def test(M, gap, count):
    # Recover c,y from y^5-c^5=M and y-c=gap.
    count[0] += 1
    n, rem = divmod(M, gap)
    if rem:
        return
    count[1] += 1
    z, rem = divmod(16*n + 4*gap**4, 5)
    if rem:
        return
    w = isqrt(z)
    if w*w != z:
        return
    count[2] += 1
    t2 = w - gap*gap
    if t2 <= gap*gap:
        return
    t = isqrt(t2)
    if t*t != t2 or (t-gap)%2:
        return
    c,y = (t-gap)//2, (t+gap)//2
    assert y**5-c**5 == M and 0<c<y
    return c,y

assert test(71**5-29**5,42,[0]*3)==(29,71)
assert test(31**5-15**5,16,[0]*3)==(15,31)
H = 400
scales = checks = 0
count = [0,0,0]
for v in range(1,H+1):
    for u in range(1,v+1):
        m = u**5+v**5
        for B in range(1,isqrt(isqrt(10*v-1))+1):
            delta=gcd(B,5)
            if B**4 >= 2*delta*v:
                continue
            scales+=1
            g=B**5//delta
            M=m*B**5
            for t in range(1, (2*delta*v-1)//B**4+1):
                d=t*g
                if d**5>=M:
                    break
                checks+=1
                pair=test(M,d,count)
                if pair:
                    raise ArithmeticError(B*u,B*v,*pair)
print("479 reduced height",H,"scales/pairs",scales,"gaps, divisors, first squares",count)
assert count[0]==checks
