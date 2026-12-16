# 111 · Adaptive interval nets on monotone chains

[Indexed question](../../catalog/GreensOpenProblems/111.md) · [Investigation](111.md) · [Lean source](Net21.lean)

**Partial.** Partition the given set into nonempty chains of lengths $n_1,\ldots,n_b$. Along each chain both coordinates are monotone, in either direction and allowing ties. Then for each positive integer k one can hit every closed axis-parallel rectangle containing at least k points, using a subset of size at most
$$
\left\lfloor\frac{(\sum_i\sqrt{n_i})^2}{k}\right\rfloor.
$$
This remains linear in $n/k$ for families with $\sum_i\sqrt{n_i}=O(\sqrt n)$, even with unboundedly many chains. For instance lengths $1,4,\dots,4^j$ give a bound below $3n/k$, since $(2^{j+1}-1)^2<4^{j+1}-1$. The coarser bound $bn/k$ follows by Cauchy–Schwarz. In particular at $k=1000$, the half-size conclusion holds whenever $(\sum_i\sqrt{n_i})^2\le500n$.

## Integer certificate

A rectangle cuts each chain in a contiguous interval of indices. Each one-coordinate condition has that property by monotonicity and intersections preserve it. This includes degenerate rectangles and empty traces.

Take positive integer weights $w_i$ and a positive scale Q with $Qn_i\le w_i^2$. Write $W=\sum_i w_i$. In chain i select the points of one-based ranks $t_i,2t_i,\ldots$ through $n_i$, with $t_i=\lceil kw_i/W\rceil$. Every block of length at least $t_i$ meets this selection, since the first positive multiple strictly after the preceding index lies within the first $t_i$ positions of the block. The number selected in that chain satisfies
$$
Qk\lfloor n_i/t_i\rfloor\le W w_i .
$$
A missed rectangle with trace lengths $m_i$ would have $m_iW\le(t_i-1)W<kw_i$ in every chain. Summing gives $W\sum m_i+b\le kW$, too small for a rich rectangle.

The six Lean declarations prove these integer estimates and the construction. In `Net21.hit`, the chain point map is indexed from zero, the mass is W and the count per query is supplied with a certified contiguous block of that length. Rows may be empty in the model. The application uses disjoint nonempty rows and actual counts, with the empty input handled by an empty net. The marks are inside their respective rows because $j<\lfloor n_i/t_i\rfloor$ implies $(j+1)t_i\le n_i$ and $t_i>0$.

To remove rounding slack take $Q=s^2$ and $w_i=\lceil s\sqrt{n_i}\rceil$. The upper bound $W^2/(Qk)$ tends to the displayed real bound as s grows. For a sufficiently large integer s it is strictly below the next integer above that limit. The selection for this s therefore suffices. One can alternatively use the real weights directly in the written argument.

## Limits

The method can lose an unbounded factor on a square grid with side length h. A monotone chain of distinct points has length at most $2h-1$, since at least one of two coordinate ranks must change at each step. Thus $\sum_i\sqrt{n_i}\ge n/\sqrt{2h-1}$. This limits the estimate from this decomposition, without giving a lower bound on arbitrary weak nets. The original problem permits points outside the input.

Run `lake env lean batches/021/Net21.lean` from the repository root with Lean 4.16.0. All six declarations compiled with dependencies contained in `propext`, `Quot.sound` and `Classical.choice`. The real rectangle interpretation, the limiting argument and the comparison with the unrestricted question are written mathematics.
