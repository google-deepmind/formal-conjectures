# 494 · A sharp threshold for the distinct-column count

This independent special case uses the real zero-one rank from the [catalog](../../catalog/Wikipedia/494.md). It gives a particularly short protocol and a sharp threshold for a structural statement. No priority claim.

**Claim.** If the real rank is r and the number R of distinct rows exceeds (5/8)2ʳ, there are at most r+2 distinct columns. Thus D ≤ ⌈log₂(r+2)⌉ + 1. Bob sends the column index among distinct columns and Alice returns the answer. The same argument applies after transposing. The strict inequality cannot be relaxed in the column count.

Choose r basis columns. The resulting row patterns form a set T in the Boolean cube, with |T|=R because the other columns are linear combinations. Each column has a unique real coefficient vector a and a·x belongs to {0,1} for all x in T. The argument includes the zero vector and the empty basis. Empty input domains have a constant protocol.

For each coordinate, some pair of points differing only there lies in T, since T occupies more than half the cube. Subtracting the two outputs forces the coefficient to be 0, 1 or −1. Four nonzero coefficients are impossible. Fixing the other bits and complementing those of negative sign would require a sum of four bits to take one of two consecutive values on more than ten of sixteen patterns on average. The two largest layers together have only 6+4 points.

A negative singleton is excluded by the half-cube bound. Apart from zero and basis columns, the only possibilities are

* xᵢ + xⱼ, failing on (1,1),
* xᵢ − xⱼ, failing on (0,1),
* xᵢ + xⱼ − xₖ, failing on (0,0,1) and (1,1,0).

Indeed on three bits, after complementing the negatives the two allowed layers must be the middle layers, forcing one negative. On two bits two negatives allow just one pattern.

Each failure set is an affine subspace of codimension two over the two-element field. The third type is given by xᵢ=xⱼ and xᵢ+xₖ=1 modulo two. The failure set identifies the support by the coordinates that affect membership and then identifies the signs by the listed patterns. Two distinct such sets thus intersect in at most one eighth of the cube, since any nonempty intersection is a proper affine subspace of each. Their union has density at least 3/8, impossible since it misses T. Hence there is at most one additional form.

**Boundary.** For any r ≥ 3 use all rows x satisfying x₁+x₂ ≤ 1 and x₁+x₃ ≤ 1. They have density 5/8. Include the r projections, zero and both indicated sums as columns. The row set contains all unit vectors, certifying rank r and distinctness of the r+3 columns. This refutes the non-strict version of the structural claim, not the general communication bound.

[Exact experiment](dense.py) enumerates all ternary coefficient vectors on six bits, enough for every pair of surviving forms up to relabeling. It checks all 5,460 unordered pairs of nontrivial forms, and boundary matrices of ranks 3 to 12. [Output](dense.log). The first limitation is the density assumption, which can fail on both sides. A next test is to classify the extra forms allowed at equality where four-coordinate supports enter. The Lean program addresses only the fixed-code protocol, with roles exchanged for columns by symmetry of protocol trees.
