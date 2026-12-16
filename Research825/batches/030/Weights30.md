# 196, 198–200 · Quantitative exclusion of qubit product constructions

[Lean source](Weights30.lean) · [10,10](196.md) · [11,6](198.md) · [12,6](199.md) · [12,10](200.md)

**Partial.** Suppose a pure state on n parties of dimension $2q$ is a product of an n-qubit state and an n-party state of local dimension q, after identifying each local space with $\mathbb C^2\otimes\mathbb C^q$. Allow a further arbitrary local unitary on each party. Such a construction cannot give any of the four target AME states. The table also gives a gap in squared fidelity from every exact AME state, conditional only on such a state existing.

| n | Balanced size k | Mean normalized purity at least | Squared fidelity at most |
|---|---:|---:|---:|
| 10 | 5 | 32/21 | $1-11/1344$ |
| 11 | 5 | 8/7 | $1-1/448$ |
| 12 | 6 | 10/7 | $1-3/896$ |

The bound applies to each of q equal to 3 and 5. The local dimension of [197](197.md) is three and has no such factorization. Coupled constructions remain possible. No priority claim is intended.

## Linear constraints for the qubit factor

Use the weight-enumerator framework of [Scott](https://arxiv.org/abs/quant-ph/0310137) and [Huber et al.](https://arxiv.org/abs/1708.06298). Let $A_j$ sum squared expectations of all tensor products of I, X, Y, Z on n qubits with j nonidentity entries. In particular $A_0=1$. Expanding reduced states in this orthogonal basis yields
$$
 B_i=2^i\sum_{|S|=i}\operatorname{tr}(\rho_S^2)
 =\sum_{j=0}^i\binom{n-j}{i-j}A_j .
$$
Each Pauli string contributes once for each S containing its support. Let $p_i=B_i/(2^i\binom ni)$ be the mean purity. Complementary reductions of a pure state have the same nonzero spectrum by singular value decomposition, hence $p_i=p_{n-i}$.

On two copies let $F_j$ swap site j. For any chosen r sites, take the product of $I-F_j$ on those sites and $I+F_j$ elsewhere. This is positive semidefinite because the factors commute and have eigenvalues zero and two. A swap on S has expectation $\operatorname{tr}(\rho_S^2)$ in two identical copies, by contraction of the indices. Expand and average over r-site choices to obtain
$$
 S_r=\sum_{i=0}^n [x^i] (1-x)^r(1+x)^{n-r}\,p_i\ge0 .
$$
The coefficient counts i-site swap terms with the sign determined by the size of their intersection with the chosen r sites.

## Certificates

The scaled tests used below have the following coefficients on $B_0,\ldots,B_k$. They follow by substituting the expression for $p_i$ and folding the sum at k, counting the middle term once when n is even.

| n | Test | Coefficients |
|---|---|---|
| 10 | $1440S_8$ | 2880, −864, 208, −24, −12, 5 |
| 10 | $32S_{10}$ | 64, −32, 16, −8, 4, −1 |
| 11 | $2640S_8$ | 5280, −1200, 168, 20, −22, 5 |
| 12 | $31680S_8$ | 63360, −10560, 480, 432, −136, −20, 15 |

For n equal to 10, 11 and 12 respectively, substitution gives
$$
\begin{aligned}
2(B_5-384)&=1440S_8+96S_{10}+384A_1+128A_2+48A_3,\\
5(B_5-528)&=2640S_8+1260A_1+444A_2+156A_3+22A_4,\\
15(B_6-1320)&=31680S_8+10560A_1+3720A_2+1512A_3+296A_4+20A_5.
\end{aligned}
$$
All right sides are nonnegative. Divide the resulting lower bounds on $B_k$ by 252, 462 and 924. This gives the table for the qubit factor. The product state has at least as large a mean normalized purity since the normalized purity of the other factor on each cut is at least one and the factors multiply. Local unitaries preserve these purities. AME would require exactly one.

## Distance from a perfect tensor

Take a cut attaining at least the displayed qubit mean R. Undo the local unitaries on both states, keep just the k selected qubits and discard everything else. The exact AME state becomes $I/m$ with $m=2^k$, while the candidate gives a density matrix with eigenvalues $\lambda_i$ satisfying $m\sum_i\lambda_i^2\ge R$. The positive and negative deviations $\lambda_i-1/m$ have equal total magnitude D, the trace distance between the reduced states. Thus
$$
 2D^2\ge\sum_i(\lambda_i-1/m)^2\ge(R-1)/m.
$$
This D cannot exceed the trace distance of the original states. Indeed the projection onto positive deviations lifts to a projection on the full system with the same probability difference, bounded by the positive eigenvalue of the difference of the two pure-state projectors. Their difference has rank at most two, trace zero and squared Hilbert–Schmidt norm $2(1-|\langle\psi,\phi\rangle|^2)$. The positive eigenvalue, or zero for identical rays, is $\sqrt{1-|\langle\psi,\phi\rangle|^2}$. This proves the claimed fidelity gaps.

## Verification boundary

Run `lake env lean batches/030/Weights30.lean` from the root. Six declarations compiled under Lean 4.16.0 and each axiom list used only `propext` and `Quot.sound`. The three certificates check homogeneous integer identities with variable $A_0$. Evaluating them at standard basis vectors proves equality of all integer coefficients, so the identities also hold over the reals. The three mean inequalities are checked for integer input with the stated positivity hypotheses. Their real versions follow directly from the same identities with nonnegative terms. The Hilbert-space reduction, swap coefficients, passage to real scalars and fidelity bounds are written arguments outside the Lean verification.
