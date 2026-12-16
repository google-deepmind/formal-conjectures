# 163 · Integer character inversion for multiquadratic descent

[Indexed question](../../catalog/Millennium/163.md) · [Research report](163.md) · [Lean source](Twists25.lean)

**Verified discrete statements only.** Let G be the binary words of length d. Index the rows and columns of a matrix H by G and set
$$
H_{ab}=(-1)^{\sum_j a_j b_j},\qquad (Hf)(b)=\sum_a f(a)H_{ab}.
$$
The development uses integer arithmetic throughout. No division in a field or assumption of analytic continuation enters the code.

## Checked results

* `Word`, `chi` and `total` encode the words, signs and sums by recursion on the length. The empty word gives a one-entry matrix.
* `symmetric` and `trivial` give symmetry and the constant column at the zero word. `trace` says the corresponding transform entry is the sum of all inputs.
* `negative`, `total_add`, `add` and `subtract` give linearity for signs, addition and subtraction. `even` and `odd` give the transform on the two halves as the sum and difference of the shorter transforms.
* `inversion` proves $H(Hf)=2^d f$ for every integer input f. The two shorter transforms combine twice, cancelling the cross terms and doubling the desired half. Applying this identity to an indicator of a single word, via `impulse`, gives `orthogonal`,
$$
\sum_{x\in G} H_{ax} H_{xb}=2^d\mathbf1_{a=b}.
$$

Reproduce with `lake env lean batches/025/Twists25.lean` from the root. All twelve named checks compiled with Lean 4.16.0 and each axiom list was contained in `propext` and `Quot.sound`.

## Arithmetic interpretation outside the formal check

Suppose K is a multiquadratic extension of the rationals of degree $2^d$ and E descends to the rationals. A choice of d independent square classes identifies its Galois group with G. On the finite-dimensional rational Mordell–Weil space $E(K)\otimes_{\mathbb Z}\mathbb Q$, commuting involutions split simultaneously into sign eigenspaces. Indeed each involution splits a vector v into $(v+gv)/2$ and $(v-gv)/2$, preserving all previous eigenspaces. Let $m(a)$ be the dimension for character a. The trace vector is $t=Hm$, whence $Ht=2^d m$. In particular the full rank is $t(0)=\sum_a m(a)$. The multiplicities can be tested for consistency by checking that every transformed trace is nonnegative and divisible by $2^d$.

The total alone cannot identify the summands. Already in dimension one the two integer vectors $(1,0)$ and $(0,1)$ have the same total and different transforms. Likewise a zero sum of putative order-minus-rank defects would not force each defect to vanish. Full character information would suffice by inversion.

The formal check does not identify the eigenspaces with rational twists, construct an L-function, compare Euler factors, prove meromorphic continuation or equate orders to ranks. Those are separate obligations. An arbitrary elliptic curve over an arbitrary number field need not be of this descent type.
