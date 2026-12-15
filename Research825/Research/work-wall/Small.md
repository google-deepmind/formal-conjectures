# Finite checks for the remaining graph entries

[small.cpp](small.cpp) checks these [Written on the Wall II statements](../../catalog/WrittenOnTheWallII/README.md) on connected simple graphs of orders two through eight, respecting the minimum order and divisibility restrictions. The results are computations with ordinary integers. No general conclusion follows from this finite enumeration.

| Entry | Conjecture | Test |
|---:|---|---|
| 667 | 40 | Compare twice the largest induced forest size to the path cover number plus bipartite size plus one. |
| 668 | 84 | Multiply induced tree size by minimum degree and compare to twice the radius. See the [general argument](WOW84.md). |
| 670 | 133 | Compare $n$ times the path excess over radius to the sum of local independence numbers when there is no four-cycle, and to $n$ otherwise. |
| 674 | 177 | Compare leaf count plus bipartite size to twice independence plus second-smallest degree. |
| 675 | 180 | Compare the same sum to one plus independence plus the largest even-distance count. |
| 676 | 182 | Check square degree on the periphery of the square, plus original diameter. |
| 677 | 183 | Check maximum square degree plus twice the radius of the square. |
| 678 | 189 | Test traceability when every even-distance count is at most one plus the second-smallest degree. |
| 679 | 190 | Test traceability when the leaf maximum plus one is at most twice the second-smallest degree. |
| 680 | 199 | Test traceability when the induced tree order minus two is at most vertex connectivity. |
| 681 | 298 | Compare total domination with the annihilation number, adding one exactly in the absence of a four-cycle. |
| 683 | 384b | Compare twice the minimum 2-dominating set size to twice the order minus the number of distinct triangle counts. See the [partial proof](WOW384b.md). |
| 684 | 389a | Check the exact first quartile at orders four and eight. |
| 686 | 389a ceiling | Check the rounded-up first quartile at orders three through eight. |

## Coverage and invariants

Label vertices by nondecreasing degree. When choosing the edges from a vertex to later vertices, its full degree becomes known and the search can reject any decrease. Each retained labelled graph represents exactly $n!/\prod_i m_i!$ unrestricted labelled graphs, where $m_i$ are the multiplicities of its distinct degrees. Indeed there are this many placements of the degree classes, and within each placement we can recover the sorted graph by retaining label order within each class. Summing these weights recovers the full counts. As a second count, the number of connected labelled graphs of order $n$ equals $2^{\binom n2}$ less the number with a proper component containing vertex zero. A component of size $j$ contributes $\binom{n-1}{j-1} c_j 2^{\binom{n-j}{2}}$ where $c_j$ is the connected count at order $j$.

| Order | Enumerated in degree order | Labelled coverage |
|---:|---:|---:|
| 2 | 1 | 1 |
| 3 | 2 | 4 |
| 4 | 9 | 38 |
| 5 | 61 | 728 |
| 6 | 787 | 26704 |
| 7 | 15384 | 1866256 |
| 8 | 580950 | 251548592 |

For each induced subgraph the program computes connected components by breadth-first layers. Equal-layer edges detect failure of bipartiteness, and the edge count detects forests. An induced tree of maximum degree at most two is an induced path. Deleting the complement of each disconnected induced subgraph tests vertex connectivity, with $n-1$ as the default. Distances in the square are the original distances divided by two and rounded up. Two vertices with at least two common neighbors detect any four-cycle, including one with chords.

For $n\ge3$, the internal vertices of a spanning tree form a connected dominating set. Conversely, span such a set by a tree and attach each remaining vertex to it by a single edge. Maximizing leaves is thus equivalent to minimizing connected dominating set size. The order-two tree has two leaves. The path endpoint dynamic program extends a path on $S\setminus\{v\}$ by one edge to $v$. The cover recursion partitions the vertices into path sets. Domination and independence use all masks, including neighborhoods for local independence. Non-strict inequalities use exact integers, without rounding half-integers.

## Two additional ranges for 684 and 686

Write $M$ for the largest degree multiplicity, $A$ for the number of vertices of degree at most two, $k=\lceil n/4\rceil$ and $q=d_k$ in nondecreasing order. The target is $\gamma_2<M(q+A)$. For $n>2$ we have $M\ge2$ by the pigeonhole principle. If $q\ge3$, then $k\le A+M(q-2)$, hence $M(q+A)\ge k+2M+(M-1)A$. The cut argument of [384b](WOW384b.md) gives $\gamma_2\le(n+A)/2$. It follows that the claim holds when $q\ge3$ and $n<8M$.

It also holds when $n\ge76M$. Indeed $q\le2$ would imply $k\le 2M$, impossible in this range. Choose a set by taking vertices independently with probability $p=1/8$ and let $r=1-p$. Add every outside vertex having fewer than two chosen neighbors. This produces a 2-dominating set. Its expected size is bounded by
$$
np+A+M\sum_{d\ge3}\bigl(r^{d+1}+dp r^d\bigr)
=np+A+M\left(\frac{r^4}{p}+\frac{r}{p}-pr-2pr^2\right).
$$
The parenthesis is $5831/512$ and is strictly below $23/2$. Consequently the expectation is less than $n/8+A+23M/2\le n/4+A+2M\le M(q+A)$. Some outcome suffices. These arguments use the ceiling quartile, agreeing with the exact quartile at multiples of four. The [floor variant](Eleven.md) fails in general.
