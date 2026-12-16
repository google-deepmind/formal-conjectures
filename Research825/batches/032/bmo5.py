"""207. Inverse 3-adic sieve on levels, with exact finite replay."""
def children(node, p):
    # After k inverse blocks the transformed counter is
    # (C * 2**(A-b) + A + D) / p, p = 3**k. A = t mod (2*p).
    t, b, C, D = node
    q = 3*p
    for bit in (0, 1):
        c = (1+bit)*C + 20*bit*p
        d = D - 3*bit*p
        h = b+bit
        v = (c*pow(2, t-h, q) + t + d) % q
        assert v % p == 0
        # The three lifts all have the same exponential term mod 3p.
        T = t + 2*p*(v//p)
        assert 0 <= T < 2*q
        assert (c*pow(2, T-h, q) + T + d) % q == 0
        yield T,h,c,d


def invert(A, depth):
    a,z = A,(20 << A)+A+1
    for _ in range(depth):
        opts = []
        for j in range(3):
            if z % 3 == 0 and a+5 <= z//3 <= (20 << a)+a+1:
                opts.append((a,z//3))
            a -= 1
            z += (20 << a)-3
        assert len(opts)<=1
        if not opts:
            return False
        a,z = opts[0]
    return True


def sieve(limit, depth):
    nodes = [(0,0,20,1), (1,0,20,1)]
    p = 1
    peak = 0
    for i in range(1, depth+1):
        nodes = [u for v in nodes for u in children(v,p) if u[0] <= limit]
        p *= 3
        if 2*p <= limit:
            assert len(nodes) == 2**(i+1)
        if i <= 7:
            residues = {n[0] for n in nodes}
            assert len(residues)==len(nodes)
            for A in range(3*i, 3*i+2*p):
                assert invert(A,i) == (A%(2*p) in residues)
        peak = max(peak,len(nodes))
        if i in (10,15,20,25,30,35,40,45,50) or not nodes:
            print("207 depth, surviving residues, peak",i,len(nodes),peak)
        if not nodes:
            return i
    raise AssertionError("survivors remain")


def forward(stop):
    a,b,n = 0,5,0
    while a < stop:
        f = (10 << a)-1
        assert b != f-1
        if b >= f:
            a,b = a+1,b-f
        else:
            b = 3*b+a+5
        n += 1
    print("207 direct steps, first unchecked level, b mod 1000003",n,a,b%1000003)


if __name__ == "__main__":
    depth = sieve(100_000_000, 75)
    forward(3*depth)
