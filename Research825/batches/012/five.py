"""ID 062. Exact remaining slice-width checks for five directions."""
from itertools import product, combinations_with_replacement

assert __debug__
for length, expected in [(5, 295), (7, 514)]:
    checked = 0
    j = (length - 3) // 2
    for h in combinations_with_replacement(range(length//2 + 1), 5):
        if sum(h) != length:
            continue
        H = tuple(x for x in h if x)
        # S counts the absolute coefficients on the zero entries of h.
        for S in (range(1, 3) if len(H) < 5 else [0]):
            for g in product(*(range(4*i) for i in H)):
                assert all(6 % i == 0 for i in H)
                ratios = sorted(6*v//i for v,i in zip(g,H) for _ in range(i))
                if ratios[0] >= 6:
                    continue
                if sum(ratios[-j:]) - sum(ratios[:j]) + 6*S >= 18:
                    continue
                checked += 1
                assert any(sum(abs(v-k*i) for v,i in zip(g,H))+S < length
                           for k in range(4))
    assert checked == expected
    print('062 length, narrow slices excluded by a shorter relation', length, checked)
