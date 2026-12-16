# 180 · A rational-ray obstruction and projector reconstruction in dimension 56

[Indexed question](../../catalog/OpenQuantumProblems/180.md) · [Report](180.md) · [Lean source](Gram26.lean)

**Partial.** In any candidate family with the prescribed overlap, at most **two** rays can have representatives in $\mathbb Q(i)^{56}$ in a given orthonormal basis. This restricts an arithmetic search space. It does not exclude arbitrary complex coordinates. A rational ray here means that some nonzero scalar multiple has Gaussian-rational coordinates. The normalized vector itself may contain irrational entries.

## Three rays

Suppose three such rays occur. Clear denominators independently, obtaining nonzero Gaussian-integer vectors X, Y, Z. Let a, b, c be their squared norms, positive integers, and let u, v, w be their three cyclic Hermitian inner products. Let $N(x+iy)=x^2+y^2$. Scaling cancels in the normalized overlap. Thus all three equations
$$
57N(u)=ab,\qquad57N(v)=bc,\qquad57N(w)=ca
$$
must hold. Multiplying shows $57N(57uvw)=(abc)^2$.

The integer equation $57(x^2+y^2)=z^2$ forces $z=0$. First $3\mid z$, so write $z=3t$. Then $19(x^2+y^2)=3t^2$. Since squares are zero or one modulo three, both x and y are multiples of three. Dividing all three entries by three returns a solution with smaller absolute last coordinate whenever z is nonzero. This contradicts positive abc.

For a pair alone the restriction is sharp. Take the first coordinate vector and the normalization of $(1,6,4,2,0,\ldots,0)$, whose squared norm before normalization is 57. This does not claim that the pair extends to a full SIC.

## Linear test for a proposed witness

For normalized vectors $v_i$ let $P_i=v_i v_i^*$ be their rank-one projectors. Their Hilbert–Schmidt Gram matrix G has entries $\operatorname{tr}(P_iP_j)=|\langle v_i,v_j\rangle|^2$. With 3136 vectors and the target overlap, $M=57G=56I+J$ for J the all-ones matrix. Thus
$$
(3192I-J)M=178752 I.
$$
This reconstructs coefficients from their image. The integer identity extends to real coefficients by testing the standard basis vectors and using real linearity. In particular the projectors form a basis of the 3136-dimensional real space of Hermitian matrices. Since each row sum of G is 56, $\sum_i P_i-56I_{56}$ is orthogonal to that basis and hence vanishes. This necessary condition can reject a proposed witness. A correct row sum on its own does not verify each overlap.

## Verification boundary

The Lean file uses ordered integer pairs for Gaussian integers. The declarations `squares`, `divide`, `scale` and `descent` prove the divisibility argument. The declarations `norm_product`, `twist` and `triangle` prove incompatibility of the three integer equations. The declarations `row_sums`, `reconstruct` and `unique` handle the integer matrix on the first 3136 entries of a sequence. Run `lake env lean batches/026/Gram26.lean` from the root. All ten named declarations compiled with Lean 4.16.0 and used only dependencies from `propext`, `Classical.choice` and `Quot.sound`. The conversion from complex vectors, extension of scalars and interpretation by projectors are written arguments. A witness for the actual complex existence statement is not supplied by these lemmas.
