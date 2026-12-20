# Follow-up to batch 081 · ID 456 · 20 December 2026

**Computational partial result.** If N is 5-hyperperfect it has **at least six distinct prime divisors**. This supersedes the unfinished small region in [the first report](../456.md). No conclusion on existence for arbitrary support follows. This is a finite computation with a coverage argument on paper, not a Lean theorem or a priority claim.

The original searches covered one through four prime divisors, and the large and middle regions for five. Suppose exactly five remain. As proved there, the first two primes have to be 7 and 37, with the exponent of 7 at least four. Let p be the third. The reciprocal-divisor bound gives

    6/5 < σ(N)/N < (7/6)(37/36)(p/(p−1))³.

The right side decreases and is less than 6/5 at 4000, as verified by integer cross multiplication. Trial division therefore supplies exactly 538 possible p between 37 and 4000, exclusively. Larger primes four and five are unrestricted except for the proved dynamic inequalities. Exponents are unrestricted above.

[check456.py](check456.py) starts each tree with the lower exponents 4,1,1 on 7,37,p respectively. It reuses the ratio, divisibility, parity and coprimality rules in [the report](../456.md). At each split either every allowable next prime is tried or a free exponent with lower bound e is partitioned into e and ≥ e+1. Even composite odd candidates are retained at the last prime, so primality filtering cannot remove genuine last primes. A candidate equality stops execution with an exception. All 538 tasks returned normally, including p=1297. That tree alone visited 38,571,296 nodes.

## Reproduce

Run from this directory with Python 3, assertions enabled, and six worker processes available. Sorting removes the effect of worker scheduling.

```sh
python3 check456.py > raw.txt && sort -n raw.txt > replay.txt && cmp replay.txt trees.txt
python3 audit.py
```

[trees.txt](trees.txt) records third prime, nodes visited, odd candidates considered and largest such candidate for each completed tree. [audit.py](audit.py) independently enumerates the expected primes by divisibility and checks exact coverage and uniqueness. It checks the table, not the mathematics of each prune. The recorded totals are 81,792,962 nodes and 36,621,234 candidate tests. The largest odd candidate is 877,670,480,223. This is an outcome of the upper bounds, not a cutoff for solutions.

**Failed approach.** A single run with the previous branching order timed out in the small region. The explicit third-prime bound permits independent replay. **Next step.** For six prime divisors, first bound the least prime from (p/(p−1))⁶ > 6/5. Refine the upper bounds with consecutive primes and record subtrees separately. Nothing here proves that a witness exists or that the six-prime case would suffice to settle Minoli–Bear.
