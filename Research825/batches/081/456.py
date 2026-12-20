"""ID 456. Exact branch exhaustion for k=5 with at most four distinct primes."""
from math import isqrt


def proper(n):
    return sum({x for d in range(1, isqrt(n)+1) if n % d == 0
                for x in (d, n//d) if x < n})


def search(r):
    nodes = largest = 0

    def visit(factors):
        nonlocal nodes, largest
        nodes += 1
        n = s = b = c = 1
        tails = []
        for i, (p, e, free) in enumerate(factors):
            a = p**e
            u = (a*p-1)//(p-1)
            n *= a
            s *= u
            if free:  # exponent at least e
                tails.append((a, i, p, e))
                b *= p
                c *= p-1
            else:
                b *= u
                c *= a
        m = r-len(factors)
        q = factors[-1][0]+2 if factors else 7
        if 5*b*q**m <= 6*c*(q-1)**m:
            return
        gap = 6*n-5*s
        if gap < 0:
            if not m and gap == -4:
                raise ValueError("witness", n, factors)
            return
        if gap == 0:  # 5 does not divide n
            raise ArithmeticError(n)
        # Heuristic ONLY selects the order of two exhaustive splits.
        if m and (not tails or gap**2*b > 200*n*(n*b-s*c)):
            q = max(q, (1+(5*s-5)//gap) | 1)
            while 5*b*q**m > 6*c*(q-1)**m:
                largest = max(largest, q)
                if all(q % d for d in range(3, isqrt(q)+1, 2)):
                    visit(factors+((q, 1, True),))
                q += 2
            return
        if not tails:
            raise ArithmeticError("unexpected unsplit node")
        _, i, p, e = min(tails)
        for option in ((p, e, False), (p, e+1, True)):
            visit(factors[:i]+(option,)+factors[i+1:])

    visit(())
    print(f"omega={r} nodes={nodes} largest_odd_tested={largest} no witness")


if __name__ == "__main__":
    for k, n in enumerate((6, 21, 325, 1950625), 1):
        if 1+k*(proper(n)-1) != n:
            raise ValueError(k, n)
        print(k, n, proper(n))
    for r in range(1, 5):
        search(r)
