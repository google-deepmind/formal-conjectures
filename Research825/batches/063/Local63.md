# 369 · Degree and walk counts forced by local data

[Catalog](../../catalog/Wikipedia/369.md) · [Research](369.md) · [Lean source](Local63.lean)

**Regularity is a consequence.** For a putative 99-graph let A be its zero-one adjacency matrix, D the identity, $d_x$ the degree at x, $W=A^2$ and $U=A^3$. Walks here allow repeated vertices. A triangle containing an edge corresponds to a common neighbor of its endpoints. Thus existence and edge-disjointness of triangles in the [upstream formulation](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/Conway99Graph.lean) give exactly one such neighbor on edges. Nonedges between distinct vertices have two. For equal endpoints the two-step count is the degree. Hence
$$
W_{xy}+A_{xy}+2D_{xy}=2+d_xD_{xy}.
$$

Multiply the equation at $(y,z)$ by $A_{xz}$ and sum over z. This gives
$$
U_{xy}+W_{xy}+2A_{xy}=2d_x+d_yA_{xy}.
$$
Reversal makes the left side symmetric, so $(2-A_{xy})(d_x-d_y)=0$. Both possible entries of A force equal degrees. Now the row sum of W is the square of the common degree d, and summing the first equation yields $d^2+d+2=198+d$. Thus d is 14. In particular every neighborhood is a matching of seven edges since each neighbor has exactly one neighbor inside that neighborhood.

For distinct x and y, the second equation and one more multiplication give
$$
U_{xy}+W_{xy}=28+12A_{xy},\qquad
(A^4)_{xy}+U_{xy}=392+12W_{xy}.
$$
An edge must have 39 walks of length three and 365 of length four. A distinct nonadjacent pair must have 26 and 390. Together with the degree condition these tests reject incomplete candidate constructions when already forced walk counts exceed a bound. They are consequences of the input equations and cannot exclude a graph satisfying them.

**Verification boundary.** Lean 4.16.0 with Std compiled thirteen named declarations with dependencies confined to propext, Quot.sound and Classical.choice. The model takes a vertex list of length 99, symmetry and binary entries of A, the first displayed identity, and the evaluation and row sum laws of the identity matrix D. To instantiate it, list each vertex exactly once. The D row has its only one at the indexed vertex, so summation against it evaluates any function there. The conversion from Mathlib's graph predicates and cardinalities is written, as is the last neighborhood observation. The proof assumes neither regularity nor any degree value. Existence or impossibility of a graph remains unresolved here.
