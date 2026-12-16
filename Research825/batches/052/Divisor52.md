# 313 · Two identities for each odd prime-power factor

[Statement](../../catalog/Wikipedia/313.md) · [Lean proof](Divisor52.lean) · [Research note](313.md)

**Scope.** The catalog asks an existential question. Its divisor condition is $1+\sigma(n)=2n$, with $\sigma$ the sum of all positive divisors. This excludes zero. For any odd prime $p$ exactly dividing n to exponent $k+1$, write
$$n=2^a p^{k+1}m,\qquad X=2^{a+1},\quad U=\sigma(m),\quad G_i=1+p+\cdots+p^i.$$
Here m is positive and coprime to $2p$. This includes odd n by taking $a=0$. Each divisor factors uniquely across the three coprime factors. Summing products gives
$$1+(X-1)G_{k+1}U=Xp^{k+1}m,\qquad U\ge m.$$
This bridge from Mathlib's divisor sum is written. The standalone Lean proof takes this local equation and inequality as inputs. Its arithmetic needs only oddness of p, with primality used in the bridge.

## Output

For every such factor, $X<p$, and there is a positive **odd** y satisfying
$$Xm=p+G_{k+1}y,\qquad m=1+G_k y+(X-1)(U-m).$$
In particular $m>G_k$ and $Xm\ge p+G_{k+1}$. This rules out a single odd prime-power factor, including p itself. The case $m=1$ is explicitly excluded by `noSingle`.

For the first inequality compare the contributions from $p^{k+1}$ and $p^k$. If $X-1\ge p$, these two terms alone contribute at least $Xp^{k+1}m$ on the left before the extra unit is added. Thus $X\le p$, necessarily strict by parity. For the identities put $w=Xm-(X-1)U$. Rearrangement gives $G_{k+1}w=XmG_k+1$, so $w>0$. Since $G_{k+1}=pG_k+1$, the equation forces $w=1+G_ky$ with y nonnegative. Substitution and cancellation give $Xm=p+G_{k+1}y$. Its even left side and odd p force y odd. Substitution into w gives the second identity.

The identities still involve $\sigma(m)$, and the inequalities alone lose information. For example $n=3^2 5^2 7^2$ satisfies the size inequalities at all three odd primes but $1+13\cdot31\cdot57=22972\ne22050=2n$. To rule out more support patterns one could intersect the exact progressions for m with the possible values of $U-m$.

Lean 4.16.0 with Std compiled ten named declarations. Their axiom lists use at most propext, Classical.choice and Quot.sound. No full proof or refutation of the catalog assertion is claimed.
