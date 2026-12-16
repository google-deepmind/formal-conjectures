# 351 · The negative branch and two simultaneous divisibilities

[Catalog](../../catalog/Wikipedia/351.md) · [Research](351.md) · [Lean source](Shift60.lean)

For $p=2n+3$, the theorem `nonpositive` proves the complete equivalence in the catalog under the extra condition $y\le0$. Every odd prime admits this parametrization since it is at least three. No primality is needed for these partial results.

* Every integer y satisfies $y^5\equiv y^3$ modulo 24 by the finite residue table, hence $y^p\equiv y^3$ by induction. Comparing with $x^2-2$ in the second table forces odd x and $y\equiv7$ or $23$ modulo 24. This excludes zero.
* For $y\le-2$, the odd power is at most $-8$ while $x^2-2\ge-2$. For $y=-1$ the equation becomes $x^2=1$ and both signs work.
* In the positive branch $y\ge7$. Writing $y^p=y+(y^2-1)z$ by induction gives both
$$
x^2-y-2=(y^2-1)z,\qquad x^2-1=(y+1)(1+(y-1)z).
$$
The second quotient is odd. Consequently $v_2(x^2-1)=v_2(y+1)$, and $x^2\equiv3$ modulo $y-1$. These last consequences are written deductions from `positive`. In particular the odd divisors of $y-1$ must allow 3 as a square residue.

Congruences alone do not suffice. For $p=3$, $y=7$, $x=3$ the mod-24 comparison holds, but $x^2-2=7\ne343$. The open branch is to exclude all positive y at prime exponents.

Lean 4.16.0 with Std compiled sixteen named declarations, with only propext, Classical.choice and Quot.sound among their dependencies. The finite tables use kernel reduction. The bridge to the odd-prime hypotheses of Mathlib is written, and there is no verification of the full equivalence for arbitrary y.

## A conditional finish with only a small height estimate

The additional theorem lowHeight proves that for **all** odd exponents at least 17 and positive y no solution has $x^2<2^{74}$. The monotonicity lemma powLower and $23^{17}>2^{74}$ force $y<23$, so the residue classes leave only 7. As $7^{27}>2^{74}$, the remaining exponents are 17, 19, 21, 23 and 25. For these five in order, the moduli 9, 11, 9, 9 and 17 rule out $x^2=7^p+2$. The composite exponents cause no exception. The separate theorem noSquare lifts each finite table to every signed integer x.

The height hypothesis is essential to this deduction. No bound from a preprint enters the Lean code.
