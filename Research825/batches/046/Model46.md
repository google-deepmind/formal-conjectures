# 282 and 283 · Extracting one global coloring

[Arbitrary graphs](../../catalog/Paper/282.md) · [Finite graphs](../../catalog/Paper/283.md) · [Lean source](Model46.lean) · [Pinned module](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/ReedOmegaDeltaChi.lean#L41-L61)

**Conditional result.** A proof of the finite Reed bound suffices for arbitrary graphs. The Lean file checks the compactness and rounding arguments for an abstract adjacency relation with supplied component labels and local colorings. It requires no compactness theorem as a hypothesis.

## From finite prefixes to an infinite coloring

Assign each vertex a part and a natural index inside that part. Assume all edges stay within parts. For each part and each $n$, suppose the vertices of index below $n$ have a proper coloring by indices with a common finite palette. Call its value at index $j$ the entry $F(n,j)$, extending arbitrarily to unused indices. The rows can be chosen independently. They need not agree on overlaps.

Fix one part. Start with all row numbers. At index $j$ choose a color $c_j$ occurring on an unbounded subset of the surviving rows, then retain only rows with that color at $j$. The theorem `pigeon` proves such a choice exists by induction on the palette size. If the last color has bounded occurrences, removing those occurrences leaves an unbounded set.

Every stage has unboundedly many rows, and the stages are nested. For two indices $x,y$ choose a row at stage $1+\max(x,y)$ large enough to contain both indices. By `diagonal` it agrees with both selected colors. Thus the endpoints of every edge have distinct selected colors. The proof uses a separate row for each edge. It never assumes that the intersection of countably many nested unbounded sets is nonempty.

The theorem `compact` performs this construction independently in each part. There is no restriction on the number of parts. The theorem `reed` also handles varying local palette sizes. If local parameters satisfy $a\le w$, $b\le d$ and $2m\le a+b+2$, the common palette has size

$$
K=\left\lfloor\frac{w+d+2}{2}\right\rfloor .
$$

Indeed $m\le K$, $K\ge1$ and $2K\le w+d+2$. Assigning zero to unused indices outside the prefix is therefore valid.

## Application to the indexed conjectures

The following steps relate that abstract lemma to the upstream graph invariants on paper.

* If the extended maximum degree or extended clique number is infinite, the right side is top. Otherwise let their natural values be $d,w$.
* Choose connected components as parts. In each nonempty component choose a root. Every ball of finite radius is finite by induction, since each vertex has at most $d$ neighbors. Every vertex is in such a ball, so the component admits an injection into the naturals. Choose one in each component.
* The induced subgraph on indices below $n$ in a component is finite. Its clique number and maximum degree are bounded by $w,d$. Apply ID 283 for its coloring. A nonempty subgraph has at least one color, so unused labels below $n$ may receive zero. For an empty subgraph take one color, which satisfies the local bound even when $a=b=0$.
* The extracted coloring gives $\chi\le K$ and hence ID 282. Restricting ID 282 to finite graphs gives ID 283 by agreement of the extended and finite invariants.

The open obligation is the finite coloring estimate. This reduction supplies no proof of that estimate. The component enumeration, graph-invariant identifications and transfer to the upstream Mathlib statements are outside the Lean file.

Lean 4.16.0 with Std compiled `lean Model46.lean`. All eight named theorems report only propext, Classical.choice and Quot.sound.
