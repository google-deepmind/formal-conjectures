# 254 · A rational enclosure for the construction growth rate

[Indexed question](../../catalog/Paper/254.md) · [Lean source](Leather41.lean) · [Pinned recurrence](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean#L43-L49)

The second limit in ID 254 lies strictly between **2.28014207208 and 2.28014207219**. The Lean file checks the integer inequalities behind this enclosure. The real analysis below is a written argument. The equality with the growth rate of the maximum remains a separate obligation.

## Arithmetic checked in Lean

The natural-number recurrence has $a_0=1$, $a_1=2$ and $a_{k+2}=3a_{k+1}^2-2a_k^4$, with truncated subtraction as in the pinned definition. Theorems `basic` and `step` prove positivity and $2a_k^2\le a_{k+1}$, hence $a_k^2<a_{k+1}$. In particular the subtraction never truncates a negative result.

Write $L=2.7320506893$ and $U=2.7320508076$, treated as exact rationals. For every $k\ge10$, `narrow` proves

$$
L a_k^2\le a_{k+1}\le U a_k^2 .
$$

Indeed $r_k=a_{k+1}/a_k^2$ satisfies $r_{k+1}=3-2/r_k^2$. The interval $[L,U]$ is invariant under this map. The code checks the base at 10 by integer evaluation and the induction by squaring the two cleared inequalities and using linear arithmetic. Finally `enclosure` checks, after clearing denominators,

$$
(2.28014207208)^{1024}<L a_{10}\le U a_{10}<(2.28014207219)^{1024}
$$

with the middle comparison immediate from $L<U$ and positivity.

## Passing to the limit on paper

Put $b_k=a_k^{1/2^k}$. The strict square inequality makes $b_k$ strictly increasing. For $k\ge10$ the interval estimate gives

$$
(L a_k)^2\le L a_{k+1},\qquad U a_{k+1}\le (U a_k)^2 .
$$

Iterating and taking positive roots, for every $n\ge0$,

$$
(L a_{10})^{1/1024} L^{-1/2^{10+n}}
\le b_{10+n}\le
(U a_{10})^{1/1024} U^{-1/2^{10+n}} .
$$

The upper bound is uniformly bounded, so the increasing sequence converges. Both correction factors tend to one. The two endpoints checked in `enclosure` therefore give the claimed strict decimal bounds.

## Scope

This is an arithmetic audit of the recurrence treated by [Clay Thomas](https://oeis.org/A005154/a005154.pdf), whose work is cited in the indexed module. The argument controls the construction alone. Bounding every possible preference profile at the same exponential rate requires additional information about stable matchings.

Lean 4.16.0 with Std compiled `lean Leather41.lean`. The axiom checks for `basic`, `step` and `narrow` list propext, Classical.choice and Quot.sound. The theorem `enclosure` uses no axioms. The source defines the recurrence locally and does not import the upstream module.
