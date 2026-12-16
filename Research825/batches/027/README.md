# Batch 027 · How sparse could five SICs be?

16 December 2026 · [Previous](../026/README.md) · [Queue](../state.json)

| ID | Dimension | Minimum row support | Intersection at equality | Candidate prime bases for a pair |
|---|---:|---:|---:|---|
| [181](181.md) | 58 | 1711 | impossible | none |
| [182](182.md) | 59 | 1770 | 885 | 3, 5, 59 |
| [183](183.md) | 60 | 1830 | 915 | 3, 5, 61 |
| [184](184.md) | 64 | 2080 | 1040 | 2, 5, 13 |
| [185](185.md) | 68 | 2346 | 1173 | 3, 17, 23 |

## Source and verification boundary

Each indexed statement has its own specialization of [Yaoling Yang's solution](https://github.com/Hertaspace/sic-povm-lean/blob/e74571352233162adee70895903d82f8465fd054/SICLean/Solution.lean), based on work by Radchenko and Wheeler and Appleby, Flammia and Kopp. See [the authorship and source notes](../026/180.md). The [definition file](https://github.com/Hertaspace/sic-povm-lean/blob/e74571352233162adee70895903d82f8465fd054/SICLean/Statement.lean) uses the same complex Euclidean vectors, indexing, norm, inner product convention and reciprocal as the [pinned inventory](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/OpenQuantumProblems/23.lean). The [last assembly](https://github.com/Hertaspace/sic-povm-lean/blob/e74571352233162adee70895903d82f8465fd054/SICLean/L5/ActualProp7.lean) supplies the universal assertion.

The [external verification record](https://github.com/Hertaspace/sic-povm-lean/blob/e74571352233162adee70895903d82f8465fd054/VERIFICATION.md) reports acceptance of the theorem comparison by six kernels and the three standard axioms for each named result. It distinguishes an older whole-environment nanoda failure from successful project and theorem checks. We did not rebuild the external proof. [PR 7600](https://github.com/google-deepmind/formal-conjectures/pull/7600) already proposes the reference. These are external affirmative answers. The following independent restrictions concern possible realizations.

## Simultaneous equality in the support bound

Write the vectors as columns of a matrix in any fixed orthonormal basis. For a SIC, the sum of column projectors is d times the identity, and the sum of projectors onto the tensor squares is $2d/(d+1)$ times the symmetric projection. Indeed both sums have trace $d^2$. The traces of their squares are respectively $d^2+d^2(d^2-1)/(d+1)$ and $d^2+d^2(d^2-1)/(d+1)^2$. Each attains the trace Cauchy bound in its ambient dimension d or $d(d+1)/2$, forcing the scalar identity there.

Consequently the squared magnitudes in any row have sum d and sum of squares $2d/(d+1)$. Cauchy gives support at least $h=d(d+1)/2$, with equality exactly for constant nonzero magnitude squared $2/(d+1)$. Call such a row saturated. For background on single-row zeros see [Stacey, Eq. 27](https://www.mdpi.com/2227-7390/4/2/36) and [Szymusiak and Słomczyński](https://doi.org/10.1103/PhysRevA.94.012122).

For two distinct saturated rows the sum of the pointwise products of squared magnitudes is $d/(d+1)$ by the tensor identity. Hence their intersection has size $L=d(d+1)/4$. At each common position form the phase ratio z between the rows. The off-diagonal entries of the two identities, between rows i,j and between tensors ii,jj respectively, give
$$
\sum z=\sum z^2=0.
$$
Suppose all ratios lie in a common rotation of the roots of unity of order $p^a$ for a prime p and positive a. Remove the rotation. The count polynomial at a primitive root vanishes, hence is divisible over the integers by the cyclotomic polynomial. Evaluating at one gives $p\mid L$. For two, opposite roots have equal counts by the coefficients of $X^{2^{a-1}}+1$. Remove one member of each opposite pair and square the remaining phases. Their sum is zero, forcing $2\mid L/2$ by the same reasoning. At order two the squares are all one and impossible. Conversely a repeated full odd prime cycle or a repeated fourth-root cycle passes both moment tests whenever its length divides L. This is sufficiency for two scalar tests only.

For k saturated rows let x count the occupied ones in each column. Then $x\le b=\lfloor(d+1)/2\rfloor$ by unit norm. Counting once and twice gives
$$
\sum x=kh,\qquad \sum x^2=kh+k(k-1)L.
$$
For positive k this forces $k+1\le2b$. At equality each x is zero or b since the nonnegative slacks $x(b-x)$ sum to zero. For odd d and k=d every column has weight b. For even d and k=d−1 exactly one column is empty on those rows. This column must be a coordinate ray, with every other column having squared magnitude $1/(d+1)$ in the remaining coordinate.

[Supports27.lean](Supports27.lean) checks the finite list inequality, its equality condition and the dimension-58 divisibility contradiction. The Hilbert space argument is written mathematics. [supports.py](supports.py) enumerates the prime bases, checks the repeat constructions by cyclotomic reduction and recomputes the column counts. Run `lake build`, `lake env lean batches/027/Supports27.lean`, `sh batches/027/replay.sh` and `python3 check_index.py` from the root. See [named checks](../../checks/Supports27.json) and [finite output](../../checks/finite027.log).

Next IDs are 186–190.

## Stronger exclusion from the variance of column intersections

Suppose k is maximal in the moment bound and that, after row and column rephasing, every nonzero coordinate has phase of order dividing a power of one fixed odd prime p. Discard the unique exceptional column in even dimensions. Among the n remaining columns let r be the intersection size on the saturated rows of a uniformly random unordered pair. Put e equal to zero in odd dimensions and one in even dimensions. After scaling both vectors by $\sqrt{d+1}$, the inner product has form $e z_0+2\sum_{j=1}^r z_j$ with unit phases of that prime-power order. Its squared modulus is d+1. Reducing the identity in the cyclotomic integer ring by mapping a primitive root to one modulo p (valid since the cyclotomic polynomial takes value p there) forces
$$
(e+2r)^2\equiv d+1\pmod p.
$$
This uses the stronger joint phase hypothesis, including the remaining coordinate for even d. The moments on unordered pairs are
$$
\binom n2\mathbb E r=k\binom h2,\qquad
\binom n2\mathbb E[r(r-1)]=k(k-1)\binom L2.
$$
Indeed, a fixed row occurs on h columns, a fixed pair on L. If the mean μ lies strictly between consecutive allowed values a and c then $\operatorname{Var} r\ge(\mu-a)(c-\mu)$ by averaging $(r-a)(r-c)\ge0$. This detects obstructions missed by checking just the mean. These four exclusions use rational arithmetic in the same script and are outside the Lean list lemmas.
