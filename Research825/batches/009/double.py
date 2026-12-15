"""IDs 048 and 049. All two-index families up to a common translation per side."""
from itertools import product


def check(q):
    sets=[tuple(i for i in range(q) if s>>i&1) for s in range(1,1<<q)]
    masks={(X,Y):sum(1<<z for z in {(x+y)%q for x in X for y in Y})
           for X,Y in product(sets,repeat=2)}
    neg={X:tuple(sorted(-x%q for x in X)) for X in sets}
    def sums(A,B):
        return [masks[X,Y] for X in A for Y in B]
    def direct(S,A,B):
        return all(S[3*i].bit_count()==len(A[i])*len(B[i]) for i in range(2))
    def green(S):
        return not ((S[0]|S[3]) & (S[1]|S[2]))
    def cks(S):
        return not (S[0]&S[1] or S[1]&S[3] or S[2]&S[0] or S[3]&S[2])
    # For two indices, the cross conditions coincide before reflection as well.
    count=good=best=0
    pairs=[(X,Y) for X in sets if 0 in X for Y in sets]
    for A,B in product(pairs,repeat=2):
        count+=1
        S=sums(A,B)
        T=sums(A,tuple(neg[x] for x in B))
        assert direct(S,A,B)==direct(T,A,B)
        assert green(S)==cks(T)
        if direct(S,A,B) and green(S):
            good+=1
            m=min(S[0].bit_count(),S[3].bit_count())
            assert 2**8*m**9<=q**12
            best=max(best,m)
    print("order, normalized tests, passing, best minimum",q,count,good,best)


if __name__=="__main__":
    assert __debug__
    for q in range(2,6):
        check(q)
    for n,u in [(2,3),(3,7),(4,11),(8,40),(16,138),(27,350)]:
        assert n**8*u**9 <= (n*n)**12 < n**8*(u+1)**9
        print("n, ceiling on minimum at order n^2",n,u)
