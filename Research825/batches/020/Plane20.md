# Green 74 · Deterministic alteration for forbidden five-sets

[Lean source](Plane20.lean) · [Exact value](104.md) · [Order](105.md) · [Large-set question](106.md)

## Finite lemma

For a finite set V of vertices and a list E of forbidden sets of size five, every positive integer q gives a subset S containing no forbidden set with

$$
q^5 |S| + |E| \ge q^4 |V|.
$$

The result also accommodates repeated forbidden sets. The proof uses a deterministic decision at each vertex. For each nonempty residual forbidden set e of length at most five assign weight $q^{5-|e|}$. Initially each weight is one. When processing a vertex x, sum the weights of the sets containing x to obtain W.

* If $W\ge q^4$, discard x and remove all those sets from the constraints. The drop in total weight pays for the lost vertex.
* Otherwise keep x and erase it from those sets. None was a singleton, since a singleton already costs $q^4$. The increase in total weight is $(q-1)W\le q^5-q^4$, covered by the credit for retaining x.

The proof inducts on the vertex list, maintaining the same inequality with total weight in place of edge count. An avoided residual set guarantees avoidance of its original forbidden set. A duplicate-free vertex list is essential in the discard branch.

## Application to the grid

Use the $N^d$ points as vertices and every coplanar five-set as an edge, including collinear sets. A plane contains at most $N^2$ grid points since two coordinate projections together can be chosen injectively on its direction by taking a nonsingular minor. A line has at most N by the one-coordinate version. A noncollinear coplanar five-set can be specified by three noncollinear points followed by two points of their plane. A collinear five-set needs two points defining a line followed by three points of that line. Therefore

$$
|E|\le N^{3d+4}+N^{2d+3}\le 2N^{3d+4}
$$

for $N\ge1$. With $q=\lceil 2N^{d/2+1}\rceil$, we have $|E|\le q^4|V|/8$ and $q\le 3N^{d/2+1}$. Thus $|S|\ge (7/24)N^{(d-2)/2}$. This elementary estimate suffices for the eventual claim in 106 through dimension 197, using a singleton through dimension 100. At 198 its exponent matches but the coefficient is insufficient. A stronger edge count can be substituted in the same lemma.

## Verification boundary

The six named declarations compile under Lean 4.16.0 with dependencies contained in `propext`, `Quot.sound` and `Classical.choice`. Run `lake env lean batches/020/Plane20.lean` from the repository root. The list theorem `alteration` proves the finite statement. The translations from the real grid to the hypergraph, the edge count and the real-exponent estimates are written arguments. No proof of the general order or the large-set claim in all dimensions follows here.
