# IDs 323 and 324 · Changing the exponent

[Lean file](Order54.lean) · [Unentangled case](323.md) · [Entangled case](324.md) · [Catalog source](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean)

**Scope.** For positive m and any natural b the exact set identity is
$$
S(b^m)=\{p\in S(b):\gcd(p-1,m)=1\}.
$$
Consequently $S(b^{mn})=S(b^m)\cap S(b^n)$ for all positive m,n, without a coprimality condition on m,n. If m divides n then $S(b^n)\subseteq S(b^m)$. Equality holds for equal prime supports. Thus **each** of the two targets reduces to the subfamily with odd squarefree exponents greater than one.

## Proof and formal boundary

The Lean file uses actual natural powers and remainders. The predicate `Exact b p d` says for every natural k, including zero, that $b^k\bmod p=1$ exactly when $d\mid k$. Take $d=p-1$ for `Full`. At any prime p the disjunction `Fermat b p` follows by considering $p\mid b$ and applying Fermat's little theorem otherwise. In the first case no positive power returns one and $\operatorname{orderOf}(0)=0$ in this nontrivial residue ring. In the second case the residue is a unit. The exponents returning one are precisely the multiples of its order by Euclidean division and minimality of the positive order. Reduction commutes with powers, and natural and integer casts agree, so `Full` corresponds to the catalog's order test at that prime. This passage and the prime specialization of Fermat are written arguments.

For positive d, $d\mid mk$ iff $d/\gcd(d,m)\mid k$. Indeed in the forward direction d divides $\gcd(d,m)\gcd(d,k)$ and hence $\gcd(d,m)k$. The converse follows by multiplication. Thus `orderPower` gives the exact order after powering from the original one. Conversely, if the power has full order then the base returns one at $p-1$ by the Fermat disjunction, and every exponent returning one for the base also does so for the power. Hence the base itself has full order. This proves `fullPower` and includes p = 2. At p = 7 the base 3 has order six while $3^3$ has order two, so merely requiring m to be odd would fail.

The remaining lemmas include `intersect`, `antitone` and `sameSupport`. The latter asks for divisibilities $m\mid n^{i+1}$ and $n\mid m^{j+1}$ for natural i,j. With identical prime supports one may take both exponents equal to the largest exponent appearing in either factorization, or one for empty support. In particular let $n=\operatorname{rad}(m)$, the product of the distinct primes of m. If m is odd and greater than one so is n. Keeping b fixed preserves the base conditions of 323 or 324. The two predicted constants are unchanged because the power factor, and both prime sets in the entanglement factor, use only the support of m. The equality of prime sets gives equality of counts at **every** cutoff, so the resulting density claims are equivalent. This last application to the catalog products is written.

Lean 4.16.0 with Std compiled all eleven named results. The only dependencies shown by the axiom audit were propext and Quot.sound. No upstream Mathlib build is claimed. The reduction still requires the density for squarefree m. The order argument alone supplies no densities for intersections with progression restrictions. See 323 for a separate saturation argument.
