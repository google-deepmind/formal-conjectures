"""ID 466. Integer interval arithmetic and exhaustive rational approximation."""
S = 10**120
N = 100
B = 2_000_000


def exp_bound(lo, hi):
    # Arguments and terms in units of 1/S. All quantities are positive.
    assert 0 < lo <= hi <= 3*S
    lower = upper = left = right = S
    for j in range(1, N+1):
        left = left*lo//(j*S)
        right = (right*hi+j*S-1)//(j*S)
        lower += left
        upper += right
    # Ratios of all subsequent terms <= 3/(N+1).
    upper += (3*right + N-3)//(N-2)
    return lower, upper


e = exp_bound(S,S)
a,b = exp_bound(*e)
assert 15*S < a < b < 16*S and b-a < 10**5
# Exclude an integer in each q-scaled interval. Only its two neighbors matter.
best = (S,0,0)
for q in range(1,B+1):
    p, r = divmod(a*q,S)
    gap = S-r-q*(b-a)
    assert r>0 and gap>0
    best = min(best,(r,p,q),(gap,p+1,q))
print('466', 'width units', b-a, 'scale', S)
print('through', B, 'min certified scaled residual, numerator, denominator', *best)
