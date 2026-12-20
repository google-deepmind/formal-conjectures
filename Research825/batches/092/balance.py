"""ID 511. Prefix perturbations of a two-sided repair."""
from itertools import product
for n,left,right in product(range(2,1001),range(2),range(2)):
    d=n-left-right
    before=d//2
    after=d-before
    # Values at all monotonicity switches, allowing both endpoints to be new
    steps=[before,left,-n,right,after]
    assert sum(steps)==0
    peak=max(abs(sum(steps[:i])) for i in range(6))
    assert 2*peak<=d+5
    assert 2*peak>=n
print("511 balanced edits checked",999*4)
