# 263 · A single endpoint certificate for a whole interval

[Indexed question](../../catalog/Paper/263.md) · [Lean source](Kurepa42.lean) · [Pinned module](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/Kurepa.lean)

**Checked partial result.** For every integer $n>2$ with $\gcd(n,2048!)>2$, the left factorial of $n$ has nonzero residue modulo $n$. The Lean certificate also checks $\gcd(n!,!n)=2$ throughout $3\le n\le2048$. The first statement covers infinitely many integers, including all positive multiples of four and all positive multiples of any odd prime at most 2048.

## Why one computation suffices

Write $F_n=n!$, $L_n=!n$ and $g_n=\gcd(F_n,L_n)$. The standalone recursions start at $F_0=1$, $L_0=0$ and use $F_{n+1}=(n+1)F_n$, $L_{n+1}=L_n+F_n$. The latter agrees with the pinned sum over the range from zero through $n-1$, by adjoining the last term. This identification with Mathlib is a written observation.

For $m\le n$ each term added after $L_m$ is divisible by $F_m$. Hence every divisor of $F_m$ gives the same residue for $L_m$ and $L_n$. The special case $m=4$ gives $L_n\equiv 2\pmod4$ for $n\ge4$. The full stabilization gives the projection and transition laws

$$
\gcd(F_m,L_n)=g_m,\qquad g_m\mid g_n,\qquad
g_{n+1}\mid(n+1)g_n .
$$

For the last law, $g_{n+1}$ divides both $(n+1)F_n$ and $(n+1)L_{n+1}$. Their gcd equals $(n+1)g_n$ by projection.

The theorem `endpoint` computes $g_{2048}=2$ by kernel reduction. If $2<m\le2048$, divisibility gives $2=g_2\mid g_m\mid g_{2048}=2$. Divisibility of $L_m$ by $m$ would imply that $m$ divides $g_m$, a contradiction. This proves `first2048`.

For larger $n$, take $d=\gcd(n,2048!)$. If $n$ divides $L_n$, so does $d$. Stabilization gives $d\mid L_{2048}$, forcing $d\mid g_{2048}$. This contradicts $d>2$. The general form `sieve` accepts any endpoint certified to have gcd two.

## Limits and replay

The pinned source already proves the equivalence to the [prime variant](../../catalog/Paper/264.md) and to the [gcd variant](../../catalog/Paper/265.md), and includes two tests for $2<n<50$. Those reductions are not used in this file. For a prime above 2048 the gcd with $2048!$ is one, so this sieve alone cannot decide the missing prime cases. Extending the numerical endpoint does not remove that obstruction.

Replay with `lean Kurepa42.lean` using Lean 4.16.0 and Std. All 13 named theorems compiled. The axiom lists contain only propext and Quot.sound, with propext alone for the endpoint computation. The certificate concerns the local recursive definitions. It does not certify the full upstream conjecture.
