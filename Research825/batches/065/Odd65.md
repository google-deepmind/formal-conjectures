# 377 · An exact one-variable test

[Catalog](../../catalog/Wikipedia/377.md) · [Research](377.md) · [Lean source](Odd65.lean)

For a fixed odd positive m write $s=\sigma(m)$ and $d=\gcd(m,s)$. There exists a Descartes factorization with first component m exactly when
$$
s+d=2m,\qquad \gcd(m^2,s)=d,\qquad s/d\text{ is composite}.
$$
The second component is forced to be $w=s/d$. This is uniqueness for a fixed first component, not uniqueness of the Descartes number. The known example has $m=9018009$, $s=18035199$, $d=819$ and $w=22021$.

## Derivation

The equation $s(w+1)=2mw$ and positivity give $s<2m$ and $(2m-s)w=s$. Since w is odd, put $q=(w+1)/2$. Then $(2m-s)q=m$ and $\gcd(q,w)=1$, so $d=2m-s$. Conversely $s+d=2m$ gives $s/d+1=2(m/d)$, which ensures oddness of the quotient and recovers the equation.

The remaining coprimality test comes from
$$
\gcd(m^2,s)=d\gcd(m(m/d),s/d).
$$
Since $m/d$ and $s/d$ are coprime, equality to d holds precisely when m and $s/d$ are coprime. This check is needed for the abstract arithmetic test. For instance the synthetic inputs $m=15,s=27$ have $d=3$ and composite quotient nine, yet $\gcd(225,27)=9$. Here s is deliberately not the actual divisor sum.

## Appending a prime power

Suppose $m=Mp^t$ with p prime and $p\nmid M$, and set $S=\sigma(M)$. Unique factorization of divisors gives $s=S(1+p+\cdots+p^t)$. If $d+s=2m$, multiplication by $p-1$ and telescoping give
$$
(p-1)d=((2M-S)p-2M)p^t+S.
$$
The theorem `finalFactor` checks this identity with negative terms moved across the equality in natural numbers. Using natural truncated subtraction directly inside the coefficient would lose valid cases.

## Verification boundary

Lean 4.16.0 with Std compiled twelve declarations using at most propext and Quot.sound. The theorem `filter` takes arbitrary positive m,s and any predicate Comp. In the [upstream formulation](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/DescartesNumber.lean), specialize Comp to Nat.Composite, use that oddness of the product is equivalent to oddness of both factors, and use $s\ge1$ from the divisor one. This substitution and divisor-sum factorization are written. No global exclusion of other m follows from the test.
