# Entry 683 · A partial proof of 384b

Let $t$ be the number of distinct triangle counts at vertices of a connected graph on $n>2$ vertices. Call a set $R$ removable if every vertex in it has at least two neighbors outside it. The [claim](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b.lean) asks for $|R|\ge\lceil t/2\rceil$.

**Results here.** The claim holds if $t\ge46$, if $t$ is 40, 42 or 44, or if the number of vertices of degree at least three is at least $t$. In every graph the claimed upper bound for the 2-domination number is valid with an additive one. We do not settle the remaining cases.

## Cut argument

Write $H$ for the set of vertices of degree at least three. In a maximum cut of the induced graph on $H$, every vertex has at least half its induced neighbors across the cut, since switching sides cannot increase the cut. For either part as $R$, neighbors outside $H$ also lie outside $R$. Each vertex of $R$ has at least half its original degree outside, hence at least two. The larger part has at least $\lceil |H|/2\rceil$ vertices. Low-degree vertices realize only counts 0 and 1, so $|H|\ge t-2$, proving both cut assertions. If $t\le2$, take one vertex of degree at least two, which exists by connectedness and order.

## An absolute threshold by averaging

For $t\ge 3$ take $m=t-2$ vertices representing the largest $m$ distinct counts. In order of increasing count, the counts are at least $2,3,\ldots,m+1$. The vertex indexed by $j$ has degree at least $d_j$, the least integer $d$ with $\binom d2\ge j$.

Sample only these representatives, each independently with probability $q=3/5$. Return to the complement every sampled vertex with fewer than two unsampled neighbors. All retained vertices then have at least two neighbors outside the retained set. For the representative indexed by $j$, examine just $d_j$ neighbors, treating even the neighbors outside the sample space as independently eligible. This can only increase the chance of discarding it. The joint probability of being sampled and then discarded is bounded by
$$q^{d_j}\bigl(q+d_j(1-q)\bigr).$$
For each $d\ge3$ at most $d-1$ indices have $d_j=d$. Thus the expected number retained is at least
$$q(t-2)-\sum_{d=3}^{\infty}(d-1)q^d(q+d(1-q))
=\frac35(t-2)-\frac{2673}{500}.$$
The sum follows by differentiating the geometric series. At $t=61$ this exceeds $(t-1)/2$, and the difference increases with $t$. Taking an outcome at least as large as the expectation gives the result by integrality.

## Smaller thresholds by exact sampling

Choose exactly $k<m$ of the representatives uniformly. Conditional on selecting a given vertex, its other $m-1$ possible fellow representatives include exactly $k-1$ selected ones. If $d_j\ge m$, discarding it is impossible. Otherwise the worst case has all $d_j$ examined neighbors among the representatives. The unconditional probability of being sampled and having at most one unsampled neighbor is at most
$$
\frac{k}{m}\frac{\binom{k-1}{d_j}+(m-k)\binom{k-1}{d_j-1}}{\binom{m-1}{d_j}}.
$$
This counts zero or one unselected neighbor by symmetry. A nonrepresentative neighbor is always outside and can be replaced by an unused representative for this upper bound. Subtract the sum of these losses from $k$. The [fraction arithmetic script](triangle_bound.py) tries every $k$ for each $5\le t\le60$. For $t=40,42,44$ and $46\le t\le60$, the best lower bound strictly exceeds $\lfloor(t-1)/2\rfloor$, which suffices by integrality.

[Direct graph enumeration](diameter.py) also checks the target without using this argument on all connected labeled graphs of orders 4 through 6. The threshold is on distinct triangle counts, not on the number of vertices.
