# 062 · Five directions cannot beat one third

**Written argument with finite integer checks.** For every $0<ε<1/3$, at least six rotated copies are necessary. We use the periodic obstruction of [Malikiosis, Matolcsi and Ruzsa, §2](https://arxiv.org/pdf/1211.6138). No priority or Lean verification is claimed for this refinement.

Remove repeated unoriented normals. For the remaining $m≤5$ unit normals $u_i$ let $L$ be their lattice of integer relations. By the torus form of Kronecker's theorem, the closure of the phases $(u_i\cdot v)_i$ modulo one as v ranges over the plane consists exactly of x satisfying $h\cdot x∈ℤ$ for all $h∈L$. Thus it suffices to find such an x in $[1/3,2/3]^m$. This closed cube lies inside the open forbidden box at every width under consideration.

One normal is immediate. Rational span dimension two gives a fully periodic configuration, so the cited obstruction applies. Every nonzero relation has length (sum of absolute coefficients) at least three, and none has length four. Indeed four signed unit vectors summing to zero pair off into opposites, since a nonzero pair sum fixes its unordered unit summands in the plane. Such cancellation is impossible after grouping terms by unoriented normal. With no relations choose all halves. With one generator h start at all halves and shift by a multiple of its coordinatewise sign vector to round the dot product to an integer, moving each coordinate by at most $1/(2\|h\|_1)≤1/6$.

Only $m=5$ and rational span dimension three remain. If any index is absent from every relation, the other four have rational span dimension two. By periodicity obstruction for widths increasing to 1/3 and compactness their phase closure meets the closed cube. The omitted coordinate can be freely set to 1/2 by the lattice description.

Choose a shortest nonzero h in L, of length λ. It is primitive in L, so extend it to a basis h,g. Reorient and permute normals so h is nonnegative and sorted. Put $x_i=1/2+y_i/6$ with $|y_i|≤1$. Impose $h\cdot y=0$ for even λ and $h\cdot y=3$ otherwise. This ensures $h\cdot x∈ℤ$. A range of length at least six for $g\cdot y$ on that slice suffices by convexity.

For λ=3 there are three ones, by the triangle inequality and nonparallelism. Set the corresponding x entries to 2/3. Each remaining g coefficient is nonzero. If their absolute sum is at least three, varying the remaining x entries gives a unit interval in the dot product. Otherwise they are both signed ones, and taking both x entries initially at 1/2 gives a dot product in thirds. Its distance to an integer is at most 1/3, attainable by varying the two entries.

On the central slice the range length is $2\min_{t∈ℝ}\|g-th\|_1$ by linear programming duality (the equality multiplier is t, and the slice is feasible and compact). Rounding t to an integer gives a nonzero relation, so this length is at least λ. The slice at 3 contains a copy of the central slice scaled by $1-3/λ$, by interpolating with the all-ones vector. This settles all even λ and all odd λ at least nine.

## Remaining lengths 5 and 7

Write $S=\sum_{h_i=0}|g_i|$. Form a sorted list R of ratios $g_i/h_i$ for positive entries of h, each repeated $h_i$ times. Put $j=(λ-3)/2$. The range length on the slice at 3 is twice

$$S+\sum_{\text{largest }j} R_i-\sum_{\text{smallest }j} R_i.$$

Indeed set $z_i=(1-y_i)/2$. The constraint becomes $\sum h_i z_i=j$, with each $z_i∈[0,1]$. To maximize or minimize the weighted sum, fill units of capacity in ratio order, splitting identical ratios if necessary. Zero entries of h contribute independently.

Suppose the displayed quantity is below three. Then $S≤2$, and S is positive if h has a zero because no index is absent. Subtract an integer multiple of h from g to normalize the least ratio into $[0,1)$. The ratio spread is less than three, so now $0≤g_i<4h_i$ at every positive entry of h. The triangle inequality gives $h_i≤\lfloor λ/2\rfloor≤3$, so all ratios are integer multiples of 1/6. These are all bounds needed for [five.py](five.py).

The exhaustive loops check every normalized narrow case (295 for λ=5 and 514 for λ=7, aggregating the zero positions by S). Each has some $k∈\{0,1,2,3\}$ with $\|g-kh\|_1<λ$, impossible by independence and minimality. The argument does not require the converse that every enumerated tuple is geometrically realizable. This finishes the lower bound. Whether six suffice anywhere below one third is not decided by this argument.
