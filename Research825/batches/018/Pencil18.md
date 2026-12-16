# 096 · How many points can lie outside a proposed curve?

[Indexed statement](../../catalog/GreensOpenProblems/096.md) · [Investigation](096.md) · [Standalone Lean module](Pencil18.lean)

Suppose B meets every line of the projective plane over the prime field and each intersection has size at most K. For any proposed locus C, take $E=B\setminus C$, $t=|E|$ and let m count the lines disjoint from C. Put $v=p^2+p+1$ and $I=(p+1)t$.

List the $v$ projective lines once each. Record the sizes $r$ of their intersections with E in a list R. Every line disjoint from C hits E because B is blocking, so at least m entries are positive. Each point is incident to $p+1$ lines, corresponding to one-dimensional subspaces of the two-dimensional quotient by that point. Each ordered pair of distinct points spans exactly one line. Thus
$$
\sum r=I,\qquad \sum r^2=I+t(t-1)=t(t+p).
$$

## Three restrictions

1. The number of positive entries is at most the sum, so $m\le I$.
2. On each positive entry, $(r-1)(K-r)\ge0$. Summing gives $\sum r^2+Km\le (K+1)I$, hence
$$
Km+t(t-1)\le KI.
$$
This strengthens the first bound for $t\ge2$ and $K>0$. Equality requires every line that hits E to miss C, and every such intersection to have size 1 or K.
3. With $d=\max(0,v-I)$ one also has
$$
m d^2\le(v-m)pt(v-t).
$$
Indeed when $I\le v$ the identity $pt(v-t)-I(v-I)=vt(t-1)$ gives $md\le Id\le pt(v-t)$, and $d\le v-m$. When $I>v$ the left side vanishes. The first-moment estimate already implies this centered bound. Squaring an untruncated negative deficit would invalidate the deduction.

In particular, on any sequence with $m/p^2\to\beta$ and $t/p\to\tau$, the second restriction yields $\tau^2-K\tau+K\beta\le0$. Even without a limit for m, if a proposed approximation misses $o(p)$ points then C must intersect all but $o(p^2)$ lines. A positive proportion of disjoint lines would disprove that approximation.

Taking C empty gives $m=v$ and $t=|B|$. When $K=1000$, the limiting constraint is compatible with $\tau=2$. This method alone does not exclude the blocking sets in the problem.

## Formal scope

The seven named declarations verify the list inequalities and the conditional transfers from the two moment identities and hit count. Natural subtraction in `centered` is the positive part. The correspondence to the projective plane, the two incidence identities and the limiting discussion are written arguments. No classification of C or formal proof of the indexed theorem is claimed.

Run `lake env lean batches/018/Pencil18.lean` from the repository root with Lean 4.16.0. All seven declarations compile and their `#print axioms` dependencies are contained in `propext` and `Quot.sound`.
