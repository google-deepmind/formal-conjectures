# IDs 392 and 393 · Signed twist discrepancies

[392](../../catalog/Wikipedia/392.md) · [393](../../catalog/Wikipedia/393.md) · [Lean proof](Scale68.lean) · [Upstream definitions](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/EllipticCurveRank.lean)

Fix a rational elliptic curve and fix r in {0,1}. Give each nonzero integer d weight +1 if the twist has Mordell–Weil rank r, and −1 otherwise. Let U(H) sum these weights over both signs with |d| ≤ H, and V(H) sum over the squarefree members. Let S(H) count the latter. Keep both signs even if two curves are isomorphic. Put F = |U|, E = |V|. The deviations from one half in 392 and 393 are F(H)/(4H) and E(H)/(2S(H)), respectively, for positive H.

## Arithmetic bridges on paper

Multiplying d by a positive square m² scales the short Weierstrass coordinates by (m²,m³), a rational isomorphism preserving rank. Unique decomposition d = m²s for positive m and signed squarefree s therefore gives

$$
U(H)=\sum_{m=1}^H V(\lfloor H/m^2\rfloor),\qquad
V(H)=\sum_{m=1}^H \mu(m)U(\lfloor H/m^2\rfloor).
$$

For the second formula the coefficient at d is the sum of μ(m) over positive m with m² dividing d. This is 1 if d is squarefree and 0 otherwise, by inclusion–exclusion on primes whose squares divide d. Taking absolute values yields the two domination hypotheses of `both`. Taking absolute values before inversion would lose the cancellation. Each discrepancy is bounded by 2H.

For the denominator, each nonsquarefree d is counted at least once by the union of multiples of m² for 2 ≤ m ≤ H. The resulting bound is the hypothesis of `lower` after adding the m = 1 term to both sides.

## Lean-checked transfer

Write M(E,H,k) for the sum of E(⌊H/m²⌋) from m = 1 to k, as in `mass`. For 0 < K ≤ L and E(X) ≤ 2X, `tail` gives

$$
M(E,H,L)-M(E,H,K)\le 2\lfloor H/K\rfloor-2\lfloor H/L\rfloor.
$$

This follows by telescoping the integer inequality for m ≥ 2

$$
\lfloor H/m^2\rfloor+\lfloor H/m\rfloor\le\lfloor H/(m-1)\rfloor.
$$

For each positive integer q, choose K = 4q. If 2qK E(X) ≤ X for X ≥ N, then H ≥ K + NK² ensures that the first K terms together are at most H/(2q), and the rest are at most H/(2q). Thus qF(H) ≤ H. The proof in `transfer` uses integer arithmetic throughout. Applying this argument in both directions proves equivalence of the two little-o conditions under the domination bounds. The choice K = 2 in the tail bound also gives S(H) ≥ H/2 for H ≥ 2 after accounting for the m = 2 term. The lemma `normalize` changes the scale between H and S(H).

Lean 4.16.0 with Std compiled all seven lemmas. Every dependency check returned only `propext` and `Quot.sound`. The rank invariance, counting identities, union bound, and conversion between real limits and these reciprocal integer tolerances remain paper-level bridges. The upstream module was not compiled. The transfer applies separately to either rank. It supplies no proof of the required cancellation for either one.
