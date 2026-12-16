# Checkerboard translation differences

[Exponential bound](../../catalog/Other/218.md) · [Constant bound](../../catalog/Other/219.md) · [Lean source](Grid34.lean)

**Partial obstruction.** Suppose a nonempty binary additive grid is shattered by translates of a convex set in a real Euclidean space. Denote the n coordinate differences by $v_i$ and the difference of the two translations realizing complementary checkerboards by D. Then every n of the $n+1$ vectors are linearly independent. If n is even, **all** $n+1$ are linearly independent. This detects some degenerate candidate witnesses but allows independent vectors in the target dimension.

## Reduction from the indexed definitions

In the [additive VC definition](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjecturesForMathlib/Combinatorics/Additive/VCDim.lean) each label selects a **sum**, and a translation is chosen for every subset of index tuples. Choose two distinct indices in each coordinate of a putative witness. For each bit t take the subset of this binary box consisting of the words b with parity different from t. A witnessing translation $y_t$ gives
$$
w(b,t)=y_t+\sum_i x_i(b_i),\qquad w(b,t)\in C\iff \operatorname{parity}(b)\ne t.
$$
Write $v_i=x_i(1)-x_i(0)$ and $D=y_1-y_0$. Reverse the sign of a vector for bit zero and keep it for bit one. These signed vectors give exactly the differences from $w(b,t)$ to its single-bit neighbors and to $w(b,1-t)$.

For each rejected point w take the convex hull K of the **finite** list of accepted points. Both copies contain accepted points when $n\ge1$. Since $K\subseteq C$, the distance to w attains a strictly positive minimum at some z in K. The derivative along the segment from z to any accepted point a gives $\langle w-z,a-z\rangle\le0$, so $\langle w-z,w-a\rangle>0$. This argument works even for nonclosed C.

## What Lean checks

Use the ray relation $R(x,y)$ meaning $y=\lambda x$ for some $\lambda>0$. The strict positive side P of the displayed functional excludes zero and is closed under rays and addition. The theorem `twoCopies` converts separation and the two difference identities into strict positivity for the signed vectors at every rejected point. No Euclidean separation theorem is assumed as a new axiom. The reduction from compact convex hulls above is on paper.

A nonzero relation summing to zero selects a sign for every nonzero coefficient. Its absolute coefficients express zero in `Cone`, the nonempty sums of strictly positive multiples. The zero coefficients may be assigned arbitrary signs. The theorem `incompatible` forbids such a representation when $t=\operatorname{parity}(b)$, since all the signed generators then have positive scores.

* If the translation is missing, choose t freely. The theorem `allEdges` excludes this case.
* If an edge is missing, toggle that bit to obtain the desired parity. The theorem `noMissingEdge` excludes this case.
* If n is even, reversing every sign preserves the word parity while reversing t. One of the two sign assignments is forbidden. This is `evenIndependent`.

For odd n, a full-support relation can escape this argument because reversal changes both bits. For example in dimension one take $x_1(b)=b$, $y_t=t$, $C=\{1\}$. This realizes precisely the two checkerboards with $v_1=D=1$. The argument uses only those two labelings. To go further, one needs simultaneous constraints involving other subsets of a larger grid.

## Verification

Run `lake env lean batches/034/Grid34.lean` from the repository root. Lean 4.16.0 checked all nine declarations and their axiom lists were contained in `propext`, `Quot.sound` and `Classical.choice`. The abstract positive-sum argument is standalone. The bridge from Mathlib's real-vector representation and convexity, including the compactness argument, is unformalized. Neither full VC bound follows here.
