"""ID 574. Exact comparison of literal and accelerated recurrences."""
from math import gcd, isqrt

def least(x):
    return next((d for d in range(3, isqrt(x)+1, 2) if x%d==0), x)

def step(x):
    p = least(x)
    return p, x+p-1

def check(w):
    for i in range(len(w)):
        for k in range(1, (len(w)-i)//2+1):
            assert w[i:i+k] != w[i+k:i+2*k]
        if i+8 <= len(w):
            assert len(set(w[i:i+8])) >= 4
        if i+7 <= len(w) and len(set(w[i:i+7])) == 3:
            a,b,c = sorted(set(w[i:i+7]))
            assert w[i:i+7] == [a,b,a,c,a,b,a]

limit = 2_000_000
a = 7
literal = []
for n in range(2,limit+1):
    g = gcd(n,a)
    a += g
    if g > 1:
        assert a == 3*n
        literal.append((n,g))
x = 5
fast = []
while True:
    g,y = step(x)
    if (y+1)//2 > limit:
        break
    fast.append(((y+1)//2,g))
    x = y
assert literal == fast
w = [g for n,g in fast]
check(w)
miss = next(i for i in range(3,limit,2) if i not in w and i == least(i))
print(574,'indices through',limit,'events',len(w),'distinct',len(set(w)),'first missing prime',miss)
while True:
    g,x = step(x)
    if g == miss:
        print(574,'later hit',(x+1)//2,g)
        break
    assert x < 10**10
sharp = []
for x in range(5,100001,2):
    if x%3 == 1:
        continue
    y = x
    w = []
    for _ in range(8):
        p,y = step(y)
        w.append(p)
    check(w)
    if len(set(w[:7])) == 3:
        sharp.append((x,w[:7]))
assert sharp[0] == (843,[3,5,3,23,3,5,3])
print(574,'auxiliary seven-event extremizers',len(sharp),'first',sharp[0])
