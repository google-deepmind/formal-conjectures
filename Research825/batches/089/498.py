"""One-step test and persistent paired nines. Python 3."""
def trial(n):
    s=str(n)
    v=[int(x)+int(y) for x,y in zip(s,s[::-1])]
    t=str(n+int(s[::-1]))
    assert (t==t[::-1]) == (max(v)<10 or (v[0]==11 and set(v)<={0,11}))
    return t

for n in range(1,100000):
    trial(n)
for k in range(1,101):
    block='9'*(2*k-1)
    for x in ('0','19','721','999','980000009'):
        a='1'+block+x+block+'3'
        assert a!=a[::-1]
        for j in range(k):
            a=trial(int(a))
            assert a!=a[::-1]
print("498 criterion checked 1..99999, five families through horizons 1..100")

# Positions go from units inward. The exterior pairs force both
# possible first length changes without restricting the carry at the guard.
from random import Random
rng=Random(498)
modes=set()
for k in range(2,102):
    for center in ('','7'):
        for first,last in [('1','2'),('9','9')]:
            for _ in range(8):
                pairs=[(rng.randrange(6,10),rng.randrange(6,10)),(4,4)]
                for j in range(2*k-2):
                    a=rng.randrange(10)
                    pairs.append((a,9-a))
                pairs.append((0,8))
                a=first+''.join(str(v) for u,v in pairs)+center+''.join(str(u) for u,v in reversed(pairs))+last
                d=len(a)
                for t in range(1,k+1):
                    a=trial(int(a))
                    assert a!=a[::-1]
                    if t==1:
                        modes.add((d%2,len(a)-d))
                        lo=3
                        hi=lo+2*k-2
                        assert all(a[i]==a[-1-i]=='9' for i in range(lo+1,hi))
assert len(modes)==4
print('498 guarded windows',3200,sorted(modes))
