"""ID 282. Exhaust one block and audit threshold arithmetic. Python 3."""
from fractions import Fraction


def run():
    # Five independent bags of three, complete joins only around C5.
    N = 15
    adj = [sum(1 << j for j in range(N) if (i//3-j//3)%5 in (1,4))
           for i in range(N)]
    worst = Fraction()
    min_cut = N
    for s in range(1,1<<N):
        v = [i for i in range(N) if s>>i&1]
        cut = sum((adj[i]&~s).bit_count() for i in v)
        if len(v)<N:
            min_cut = min(min_cut,cut)
        if all((adj[i]&s).bit_count()==len(v)-1 for i in v):
            assert len(v)<=2
        worst = max(worst,Fraction(4-cut,len(v)))
    assert min_cut==6 and worst==Fraction(4,15)<Fraction(4,13)
    # Adjacent blocks have two disjoint linking edges. Forbidden colors
    # at their child endpoints rule out at most four of six permutations.
    from itertools import permutations, product
    count = 0
    for a,b,c,d in product(range(3),repeat=4):
        assert any(p[a]!=c and p[b]!=d for p in permutations(range(3)))
        count += 1
    print("masks",2**N-1,"min cut",min_cut,"max corrected excess",worst,
          "interface tests",count)
    cases = 0
    for k in range(4,401):
        for n in range(k+1,2*k-1):
            # Lower bound on total excess from universal vertices.
            assert (2*k-1-n)*(n-k)*(2*k-1)>(k-3)*n
            cases += 1
    print("small critical order arithmetic cases",cases)


if __name__ == "__main__":
    run()
