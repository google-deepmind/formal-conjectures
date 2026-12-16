"""ID 240. Finite checks of the component-group and arithmetic steps."""
from itertools import permutations
from math import lcm

def factor(n):
    p = 2
    while n > 1:
        power = 1
        while n % p == 0:
            power *= p
            n //= p
        if power > 1:
            yield p, power
        p += 1

def compose(x, y):
    return tuple(x[i] for i in y)

def power(x, n):
    a = tuple(range(len(x)))
    for _ in range(n):
        a = compose(a,x)
    return a

def order(x):
    a = tuple(range(len(x)))
    y = a
    for i in range(1,721):
        y = compose(y,x)
        if y == a:
            return i
    raise AssertionError

def run():
    # S5. Every element of p-power order must lie in an explicit p-Sylow.
    group = list(permutations(range(5)))
    count = 0
    for p,q in factor(len(group)):
        if p == 2:
            generators = [(1,2,3,0,4),(0,3,2,1,4)]
        else:
            generators = [tuple((i+1)%p if i<p else i for i in range(5))]
        H = {group[0]}
        while True:
            enlarged = H | {compose(x,g) for x in H for g in generators}
            if H == enlarged:
                break
            H = enlarged
        assert len(H)==q
        subgroups=set()
        for g in group:
            inv = tuple(g.index(i) for i in range(5))
            subgroups.add(frozenset(compose(compose(g,x),inv) for x in H))
        for x in group:
            m = order(x)
            component = dict(factor(m)).get(p,1)
            y = power(x,m//component)
            assert order(y)==component
            assert any(y in K for K in subgroups)
            count += 1
        print("240 S5 prime, Sylow order, conjugates",p,q,len(subgroups))
    assert count==360
    # Input values from external results. Test the arithmetic projection only.
    inputs = {1:1,2:2,3:3,4:8,9:27}
    values = {}
    for a in range(3):
        for b in range(3):
            i,j = 2**a,3**b
            n = i*j
            e = lcm(inputs[i],inputs[j])
            assert e==inputs[i]*inputs[j] and e%n==0
            assert e==next(m for m in range(1,e+1) if m%inputs[i]==m%inputs[j]==0)
            values[n]=e
    assert values[36]==216
    print("240 conditional arithmetic",sorted(values.items()))

if __name__ == '__main__':
    run()
