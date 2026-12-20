"""ID 456. Refine the support-size-five search. Each call checks one region."""
from collections import Counter
from math import gcd, isqrt
import sys


def prime(n):
    assert n >= 7 and n % 2
    return all(n % d for d in range(3, isqrt(n)+1, 2))


def exhaust(region):
    assert region in ('large', 'middle', 'small')
    stats = Counter()

    def visit(factors):
        n = s = b = c = 1
        tail = []
        odd = False
        m = 5-len(factors)
        stats['nodes'] += 1
        for i, (p, e, free) in enumerate(factors):
            a = p**e
            u = (a*p-1)//(p-1)
            n *= a
            s *= u
            if free:
                tail.append((a, i, p, e))
                b *= p
                c *= p-1
            else:
                b *= u
                c *= a
                odd |= bool(e % 2)
        q = factors[-1][0]+2 if factors else (11 if region=='large' else 7)
        if 5*b*q**m <= 6*c*(q-1)**m:
            return
        gap = 6*n-5*s
        if gap < 0:
            if not m and gap == -4:
                raise ValueError('check candidate', factors)
            return
        assert gap > 0
        # The threshold only orders the next split.
        if m and (not tail or gap**2*b > (300000 if m==1 else 200)*n*(n*b-s*c)):
            if len(factors)==1 and region=='middle':
                q = max(q, 41)
            q = max(q, (1+(5*s-5)//gap) | 1)
            while 5*b*q**m > 6*c*(q-1)**m:
                if not factors and region!='large' and q>7:
                    break
                if len(factors)==1 and region=='small' and q>37:
                    break
                stats['tested'] += 1
                stats['largest'] = max(stats['largest'], q)
                # Retain ALL odd last candidates, even composites.
                if m==1 or prime(q):
                    visit(factors+((q, 1, True),))
                q += 2
            return
        assert tail
        a, i, p, e = min(tail)
        ok = e%2==0 or (not odd and e%4==1 and p%12==1)
        if ok and gcd((a*p-1)//(p-1), 3*n)==1:
            visit(factors[:i]+((p, e, False),)+factors[i+1:])
        visit(factors[:i]+((p, e+1, True),)+factors[i+1:])

    visit(())
    print(region, dict(stats), 'no witness', flush=True)


if __name__ == '__main__':
    for region in sys.argv[1:]:
        exhaust(region)
