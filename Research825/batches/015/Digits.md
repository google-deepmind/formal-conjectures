# 080 · Exact digit and cube identities

[Main argument](080.md) · [Lean source](Digits.lean) · [Indexed statement](../../catalog/GreensOpenProblems/080.md)

The standalone module handles the digit construction in the proposed counterexample at order three. It takes natural numbers p and L satisfying $L^2\le p<(L+1)^2$ and $2\le L$. Thus it applies to the choice $L=\lfloor\sqrt p\rfloor$ for primes at least five. Primality is unnecessary for these identities.

* A `Pair L` consists of two natural digits below $w=\lfloor(L+1)/2\rfloor$. The code `val` is $Lu+v$. The theorem `density` proves $p<9w^2$. The theorem `unique` proves injectivity even after reducing the code modulo p. Counting the two independent digits gives $w^2$ points.
* Theorems `small`, `add_val` and `no_wrap` control both digit carries and reduction of sums. Consequently `split_sum` converts any congruence between sums of two codes modulo p to literal equality in each digit.
* Number the three step bits 1, 2 and 4. For eight coded vertices, `Face` expresses a parallelogram congruence. The theorem `cube` assumes the faces with bit 4 off, bit 4 on, bit 1 on and bit 2 on. It proves equality of the even and odd vertex sums of the high digit multiplied by the corresponding affine weight $y+\epsilon_1r+\epsilon_2s+\epsilon_3t$. The constant part cancels by the first two faces. Each step cancels by its own upper face via `weighted`.

For the application choose natural representatives for the base and three steps of each y-coordinate. Their affine weights need no reduction before applying the equality. Reducing the result modulo p and adding across coordinates shows the alternating phase exponent is zero on supported cubes. The passage to residue rings, coordinate sums and complex exponentials is a written observation.

Run `lake env lean batches/015/Digits.lean` from the repository root with Lean 4.16.0. All eight named theorems compiled. The `#print axioms` outputs use only `propext`, `Quot.sound` and, for `unique`, `Classical.choice`. The module does not verify the full counterexample. In particular it leaves the normalized Gowers estimate, quadratic correlation bound and asymptotic choice of parameters outside Lean.
