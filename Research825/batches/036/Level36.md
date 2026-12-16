# One profile and all attained levels

[229](../../catalog/Paper/229.md) · [230](../../catalog/Paper/230.md) · [231](../../catalog/Paper/231.md) · [Standalone Lean](Level36.lean) · [Indexed definitions](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/DeGiorgi.lean#L63-L95)

**Partial formalization.** There is an elementary equivalence for any positive dimension. Assume the restriction of u to each line parallel to the first axis is strictly increasing. Then all attained levels are affine hyperplanes if and only if u has a representation
$$
u(t,z)=F(t+L(z)),
$$
where L is a single linear functional on the remaining coordinates and F is strictly increasing. The first coordinate t corresponds to index zero in the Lean source. For the indexed problem, strict increase follows from the positive directional derivative by the mean value theorem.

## From a one-dimensional representation

Suppose an external theorem gives $u(t,z)=f(at+B(z))$ with B linear. Restrict to $z=0$. Strict increase gives injectivity there by `orderInjective`, and `transverse` excludes $a=0$ by comparing t equal to zero and one. Since $t\mapsto at$ is onto, `profileInjective` proves that f is injective even if the theorem did not specify its orientation. Normalize by setting $L=B/a$ and $F(s)=u(s,0)=f(as)$.

Put $q_L(t,z)=t+L(z)$. By `sameFromProfile`, two points have the same u value exactly when their q coordinates agree. By `atRange`, for each **attained** y choose any point x with $u(x)=y$. Writing $c=q_L(x)$, its full level is
$$
\{(c-L(z),z):z\in\mathbb R^{n-1}\}.
$$
The theorem `parameterize` checks the two-sided inverse with tail projection given the coordinate identities for this chart. Its direction is the graph of $-L$, linearly isomorphic to the tail space by projection, hence has dimension $n-1$. A bijection of underlying sets alone would not give this dimension statement.

## Why one common direction suffices

Conversely a level hyperplane cannot contain an entire first-axis line. Its defining nonzero linear functional therefore has nonzero first coefficient. Dividing by that coefficient puts the level in the form $q_L=c$. If $L\ne M$, the two equations $q_L=c$ and $q_M=d$ always intersect. Indeed choose w with $(L-M)(w)\ne0$, set $z=(c-d)w/(L-M)(w)$ and take $t=c-L(z)$. This verifies the incidence hypothesis `Cross` on paper. Normalizing the first coefficient is essential, since unequal proportional functionals need not have this intersection property.

The Lean theorems `parallel` and `commonDirection` use the disjointness of **distinct** levels to extract a single L. They reuse one fixed level for all points attaining its value, so they do not assume uniqueness of a level's representation. Then `recover` with section $s\mapsto(s,0)$ gives $F(s)=u(s,0)$ and recovers u. This argument also treats dimension one, where the space of tail functionals is a singleton.

## Scope of verification

Lean 4.16.0 checked all nine declarations and their axiom lists. Seven are axiom-free. The two incidence arguments use only `propext`, `Classical.choice` and `Quot.sound`. Replay with `lake env lean batches/036/Level36.lean`. The real-coordinate identities, rank calculation, mean value step and identification with Mathlib affine subspaces are written arguments. The analytic implication from the PDE to one-dimensional symmetry remains external to this file. The first formal bridge is to identify the graph direction with the kernel of the normalized functional by a linear equivalence.
