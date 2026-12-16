"""ID 208. Orbit replay and exclusion of small rational periodic directions."""
from math import gcd


def step(a, b):
    if b // 2 < a:
        return a - b // 2 - 3, 3 * ((b + 1) // 2) + 6
    return 3 * a + 5, b - 2 * a


def replay():
    a, b = 10, 12
    near = []
    for i in range(1_000_001):
        assert a >= -1 and b >= 0 and a != b // 2 + 1
        if a == -1:
            near.append(i)
        if i < 1_000_000:
            c, f = step(a, b)
            assert c + f == a + b + (5 if 2*a <= b or b % 2 else 3)
            a, b = c, f
    print("208 after 1000000 transitions", a, b, "a=-1 at", near)


def cycles(bound):
    for d in range(3, bound + 1, 2):
        if d % 3 == 0:
            continue
        for u in range(1, d // 3 + 1, 2):
            if gcd(u, d) != 1:
                continue
            x = u
            xs = []
            while True:
                xs.append(x)
                x = 3*x if 3*x < d else (3*x-d)//2
                if x < u or x % 2 == 0 or x in xs:
                    break
            if x == u:
                yield d, xs


def eliminate(d, xs):
    transitions = list(zip(xs, xs[1:] + xs[:1]))
    assert 3 * xs[-1] > d
    for x, y in transitions:
        assert 0 < x < d and x % 2 == 1
        assert (y == 3*x if 3*x < d else 2*y == 3*x-d)
    # The incoming R step at the least numerator forces E = 0 mod 3.
    m = (16*d)//3
    states = set(range(-3*m, 3*m+1, 3))
    rounds = 0
    while states:
        nxt = set()
        for e in states:
            for x, y in transitions:
                if 3*x < d:
                    e = 3*e + 5*(d-y)
                else:
                    p = e % 2
                    e = (3*e+p*d)//2 - 3*d - (3+2*p)*y
                if abs(e) > 16*d:
                    break
            else:
                nxt.add(e)
        assert nxt < states, (d, xs, len(nxt))
        states = nxt
        rounds += 1
    return rounds


if __name__ == "__main__":
    replay()
    results = [(d, len(xs), eliminate(d, xs)) for d, xs in cycles(5000)]
    assert len(results) == 55
    print("208 cycles excluded", len(results), "max period", max(s[1] for s in results),
          "max elimination rounds", max(s[2] for s in results))
