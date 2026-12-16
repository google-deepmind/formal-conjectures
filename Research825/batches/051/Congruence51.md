# 307–308 · Obstruction from the prime-power cofactors

[First congruence](../../catalog/Wikipedia/307.md) · [Two congruences](../../catalog/Wikipedia/308.md) · [Lean source](Congruence51.lean)

**Partial.** Let $p^e$ be the exact power of a prime p dividing n. Put $m=n/p^e$. If $m>1$, the first congruence alone forces $m>r$, strengthened to $m>r+1$ for odd m. A further written argument below excludes $m=r+2$ in a possible counterexample.

## From the quotient to coefficients

Under the [source hypotheses](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/Agrawal.lean#L52-L77), reduce coefficients modulo p. In characteristic p the first difference becomes
$$
 (X^{p^e}-1)^m-((X^{p^e})^m-1).
$$
Substitution by $X^{p^e}$ in the quotient by $X^r-1$ is invertible. Substitute the power indexed by an inverse of $p^e$ modulo r, which exists by coprimality. Thus $(X-1)^m=X^m-1$ in the reduced quotient. Since $X^r-1$ is monic, equality is equivalent to equality of coefficient sums in each residue class modulo r, reduced modulo p.

The Lean definition hit gives the indicator of a residue class. For an integer weight w, coeff computes the weighted coefficient sum of $X^s(X-1)^m$ by subtracting the value at s from that at $s+1$ in the previous degree. This recurrence follows by multiplying by $X-1$. The predicate Pass uses integer divisibility for equality of the folded coefficients.

## What Lean checks

If $1<m\le r$, residue $m-1$ detects exactly the coefficient $-m$ on the left and zero on the right. This remains true for $m=r$ because the top monomial then lands in residue zero. If $m=r+1$ is odd, residue zero receives the constant $-1$ and the coefficient $-m$ from degree r. The right side contributes only $-1$. In both cases p would divide m. The theorem obstruction rules this out. The proof of the second case separates the constant impulse before applying the adjacent-coefficient formula.

## One more step on paper

Any counterexample must have $r\ge3$ since the exceptional conclusion holds for smaller r. Its n must be odd. Otherwise $n>2$ and substituting the inverse of X into the first congruence and multiplying by $X^n$ gives both signs of $X^n-1$ as the same element. This would force $2(X^n-1)=0$, impossible by coprimality and the degree-below-r normal form modulo n.

Now p and m are odd. Suppose $m=r+2$. Comparing residues 0 and 2 cancels the endpoint contributions, forcing the coefficients at r and 2 to vanish modulo p. The coefficients in degrees 3 through $r-1$ vanish separately. In particular $p\mid\binom m2$ and $p\nmid m$, so write $m-1=p^a u$ with $a\ge1$ and $p\nmid u$. As $m-1$ is even, $u\ge2$. The coefficient of degree $p^a$ in
$$
 (X-1)^m=(X-1)(X^{p^a}-1)^u\pmod p
$$
is $-u(-1)^{u-1}$, which does not vanish. This degree lies between 2 and $m-2=r$, a contradiction. Thus every such cofactor is at least $r+3$ in a counterexample.

**Limit.** For prime powers n the cofactor is one. The reduction modulo p then holds identically and loses the information modulo higher powers. For other n with large cofactors, several interior coefficients can fall into the same residue. A next test is to classify cancellations when the cofactor differs from r by a fixed small integer.

Lean 4.16.0 with Std compiled eight declarations with only propext, Quot.sound and Classical.choice in the axiom lists. The quotient identification, Frobenius substitution, parity restriction and final extra step are written arguments outside the compiled model.
