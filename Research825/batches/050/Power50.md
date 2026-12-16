# 302–303 · Explicit cutoff from a smaller exponent

[Finite exceptions](../../catalog/Wikipedia/302.md) · [Constant bound](../../catalog/Wikipedia/303.md) · [Lean source](Power50.lean)

**Partial equivalence.** Take any family of natural triples with $a+b=c$ and any positive integer statistic r on that family. For every choice of positive integers p,q, consider these three assertions.

* Only finitely many triples satisfy $r^{q+p}<c^q$.
* Some natural M works for all triples in $c^q<M r^{q+p}$.
* Only finitely many triples satisfy $r^{q+p}\le c^q$.

The file proves equivalence after universal quantification over p,q. It also constructs a finite search region for the last assertion given a bound at half the excess exponent. No effective value of M for the abc problem is provided.

## Arithmetic argument

For a fixed p,q, suppose all strict exceptions have height c below H. Then $M=H^q+2$ works. Each strict exception has $c^q\le H^q$ and the remaining triples have $c^q\le r^{q+p}$. Positivity of r makes both resulting constant bounds strict.

In reverse, use a constant M for p and **twice** the denominator q. An exception even at the weak boundary satisfies
$$
r^p r^{2q+p}=r^{2(q+p)}\le c^{2q}<M r^{2q+p}.
$$
Thus $r^p<M$. Raising the strict bound to power p gives
$$
 c^{2qp}<M^p(r^p)^{2q+p}\le M^{2p+2q}\le M^{4qp}.
$$
Here $p+q\le2pq$. Consequently $c<M^2$. The file enumerates every possible triple by choosing $0\le c<M^2$ and $0\le a\le c$ and setting $b=c-a$. This avoids any assumption about finiteness of triples of bounded radical.

Keeping the same exponent in the reverse implication would fail for a general statistic. Take triples $(1,n^2,n^2+1)$ for integers $n\ge1$ with $r=n$. At $p=q=1$ all satisfy $c<3r^2$, yet all strictly exceed $r^2$. This tests the quantifier change in the reduction only.

## Bridge to the source

Instantiate the family with the [exact positive, set-pairwise and additive conditions](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/ABC.lean#L63-L75). The statistic is the product of distinct prime factors of abc, positive by the prime property and the empty-product convention. No additional pairwise restrictions are needed. A finite set is contained in the entries of a finite list and conversely.

For $\varepsilon=p/q$, strict monotonicity of the qth power on nonnegative reals identifies the two exceptional tests with their real-power formulations. An integer bound M gives the real bound with $K=(M+1)^{1/q}$. Conversely enlarge any real K to a positive integer L and take $M=L^q$. To pass to arbitrary real $\varepsilon>0$, choose a smaller positive rational and use monotonicity of the power of $r\ge1$. Neither direction assumes that the same constant works at all exponents.

**Verification scope.** Lean 4.16.0 with Std compiled nine theorems. The named checks use only propext, Classical.choice and Quot.sound. The real-power, radical and Mathlib finite-set bridges are written. It remains to produce the bounds for the actual radical at arbitrarily small positive excess exponents.
