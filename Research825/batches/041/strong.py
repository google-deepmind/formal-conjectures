"""ID 252. Exact weighted-grid model of nodal separation, no continuum inference."""
from itertools import product
from math import gcd


def check(n, m, f, lam):
    values = {(i,j): f(i,j) for i in range(n) for j in range(m)}
    adj = {}
    for (i,j), v in values.items():
        edges = [((i-1,j), i*(n-i)), ((i+1,j),(i+1)*(n-i-1)),
                 ((i,j-1),j*(m-j)), ((i,j+1),(j+1)*(m-j-1))]
        adj[i,j] = [(w,p) for w,p in edges if p]
        assert sum(p*(v-values[w]) for w,p in adj[i,j]) == lam*v
    M = max(values.values())
    def components(test):
        unseen = {x for x,v in values.items() if test(v)}
        while unseen:
            stack = [unseen.pop()]
            S = set(stack)
            while stack:
                for w,_ in adj[stack.pop()]:
                    if w in unseen:
                        unseen.remove(w)
                        S.add(w)
                        stack.append(w)
            yield S
    C = list(components(lambda v:v<M))
    for S in C:
        test = {x:(M-v if x in S else 0) for x,v in values.items()}
        lhs = sum(p*(values[x]-values[y])*(test[x]-test[y])
                  for x in values for y,p in adj[x] if x<y)
        assert lhs == lam*sum(values[x]*test[x] for x in S) < 0
        assert min(values[x] for x in S)<0
    return len(C), sum(1 for _ in components(lambda v:v<0))


def main():
    first = higher = 0
    for n,m in product(range(3,14),repeat=2):
        for a,b in product(range(-3,4),repeat=2):
            if gcd(a,b)==1:
                assert check(n,m,lambda i,j:a*(2*i-n+1)+b*(2*j-m+1),2)==(1,1)
                first += 1
        if n%2:
            assert check(n,m,lambda i,j:n*n-1-3*(2*i-n+1)**2,6)==(2,2)
            higher += 1
    print("first modes", first, "higher modes with separating ridge", higher)


if __name__ == "__main__":
    main()
