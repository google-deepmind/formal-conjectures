"""ID 257: exact signed Witt-class distance histogram and Fourier obstruction."""
def distances(a=0,b=0):
    places = []
    step = 1
    for s in range(8):
        modulus = 2**(4-s.bit_count())
        places.append((s,step,modulus))
        step *= modulus
    assert step == 2**20
    mask = (1<<step)-1
    rotations = []
    for s,stride,m in places:
        low = (mask//((1<<(stride*m))-1))*((1<<stride)-1)
        high = low << ((m-1)*stride)
        rotations.append((s,stride,(m-1)*stride,low,high))
    def generator(g):
        return tuple((1 if g<8 else -1)*int(s&g==s) for s,_,_ in places)
    def add(x,y):
        return tuple((i+j)%m for i,j,(_,_,m) in zip(x,y,places))
    H = {(0,)*8}
    if a is not None:
        for c in range(8):
            v = add(add(generator(c),generator(c^a)),add(generator(c^b),generator(c^a^b)))
            old = list(H)
            for x in old:
                y = add(x,v)
                while y not in H:
                    H.add(y)
                    y = add(y,v)
    reached = frontier = sum(1<<sum(i*k for i,(_,k,_) in zip(v,places)) for v in H)
    hist = [len(H)]
    while reached != mask:
        nxt = 0
        for g in range(8):
            pos = neg = frontier
            for s,k,j,lo,hi in rotations:
                if s & g == s:
                    pos = ((pos & ~hi) << k) | ((pos & hi) >> j)
                    neg = ((neg & ~lo) >> k) | ((neg & lo) << j)
            nxt |= pos | neg
        frontier = nxt & ~reached
        assert frontier and not (frontier & ~mask)
        reached |= frontier
        hist.append(frontier.bit_count())
    assert sum(hist[1::2])==step//2
    print("257 distance histogram",a,b,hist)
    return hist

if __name__ == '__main__':
    from itertools import combinations
    assert len(distances(None,None)) == 15
    assert len(distances(0,0)) == 9
    assert len(distances(1,2)) == 13
    # Possible positions of four nonzero Fourier coefficients of magnitude 1.
    checked = 0
    for low in combinations(range(1,32),4):
        assert any(len({(v & x).bit_count()%2 for v in low})>1 for x in (1,2,4,8,16))
        checked += 1
    print("257 excluded Fourier patterns",checked)
