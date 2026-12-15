# Entry 158 · The inverse of a connectedness-preserving bijection

**Outcome.** A written counterexample in dimension two. This is a reconstruction of Peter Lim's argument, with a simplification of the geometric construction. The proof below has not been checked by Lean. No priority claim is made.

**Sources.** [Wong's question](https://mathoverflow.net/questions/235893), [Lean statement at 91804c0](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Mathoverflow/235893.lean), Peter Lim, [*Recurrent tubes and connectedness-preserving bijections of Euclidean spaces*](https://hub.valency.io/works/W_886e5r9q), 26 October 2026, hexagon:2610.00543v1, Theorem 1.1 and §§3–8. The earlier September release was described as incomplete by [MathWorld](https://mathworld.wolfram.com/DarbouxMap.html). The October text contains the construction. The argument here uses its recurrent sections, disjoint dense connected sets and separation criterion. Global planar homeomorphisms replace the collar extensions. We only need one dimension choice, one inverse set and no measurability assertions.

The target `Mathoverflow235893.mathoverflow_235893` is universal over natural dimensions greater than one. Its predicate means that the image of **each nonempty connected subset** is connected. We construct a bijection of the Euclidean plane preserving this predicate whose inverse fails it on a line segment.

## 1. A strip with recurrent narrow sections

Set $I=[-1,1]$ and $R_j=I\times[0,j]$ for integers $j\ge 1$. We construct homeomorphisms $H_j$ of the whole plane, starting with the identity, with $H_{j+1}=H_j$ on $R_j$. Write $M_j=H_j(R_j)$ and $V_j=\mathbb R^2\setminus M_j$. The latter is open and path connected, being homeomorphic to the exterior of a rectangle.

At stage $j$ choose distinct points $q_1,\ldots,q_m$ of $V_j$ so every point of
$$
B_j=\{z:\|z\|\le j\}\setminus\operatorname{int}(M_j)
$$
is within $1/j$ of one. This follows by compactness, since the closure of $V_j$ contains $B_j$. We may take at least one point even if $B_j$ is empty. Choose distinct $t_i\in (j+1/3,j+2/3)$. There is a homeomorphism $h$ of the plane fixing $M_j$ pointwise and taking $H_j(0,t_i)$ to $q_i$ for all $i$.

To justify the last step, both lists consist of distinct points of $V_j$. Move points one at a time, avoiding previously placed targets. An open connected subset of the plane is polygonally connected, by the open-and-closed argument for the set of polygonally reachable points. Removing finitely many points retains path connectedness, by detouring around them in disjoint small disks. A compact path in the remaining open set can be followed by finitely many steps each inside a closed disk in that set, with the current point as center and the next point interior. This follows from positive distance of the path from the complement and uniform continuity. The center can be moved to that interior point by taking each radial segment linearly to the segment from the new point to the same boundary endpoint. This is a homeomorphism since the disk is convex, each ray from the new point has a unique boundary endpoint, and the continuous bijection has compact domain and Hausdorff codomain. Extend by the identity outside the disk. Finite composition does the job. The later unplaced points simply move along with the map.

By continuity at the finitely many centers, choose $0<\lambda<1$ so all images $h(H_j(a,t_i))$ for $|a|\le\lambda$ lie within $1/j$ of their respective $q_i$. Let $w$ be continuous, equal to $1$ below and at $j$, linear down to $\lambda$ at $j+1/3$, and constant thereafter. Define
$$
H_{j+1}(a,t)=h(H_j(w(t)a,t)).
$$
The domain rescaling is a global homeomorphism with inverse $(a,t)\mapsto(a/w(t),t)$. The required agreement on $R_j$ holds. Every point of $B_j$ now has one whole section $H_{j+1}(I\times\{t_i\})$ inside its open $2/j$-ball.

Let $e$ denote the union of the consistent restrictions to $R_j$. It is a continuous injection on $I\times[0,\infty)$, since each point has a relative neighborhood in some $R_j$, and any two points belong to a common $R_j$. Its restriction to $S=(-1,1)\times(0,\infty)$ is a homeomorphism onto the open set $U=\bigcup_j\operatorname{int} M_j$. Indeed, it is locally a restriction of a homeomorphism there, with the stated image. Put $L=\mathbb R^2\setminus U$. The line $f(t)=e(1,t)$ lies in $L$ by injectivity. Its initial segment $C=f([0,1])=\{1\}\times[0,1]$ is unchanged. For every $p\in L$ and every integer $j\ge\max(1,\|p\|)$, we have $p\in B_j$, so for some $t\in(j+1/3,j+2/3)$ the entire section $e(I\times\{t\})$ is within $2/j$ of $p$.

## 2. A bijection from a ray to the complement

For $j\ge1$ put $A_j=f([j+1/3,j+2/3])$. These are pairwise disjoint compact arcs in $L$ disjoint from $C$. Every nonempty relatively open subset of $L$ meets all sufficiently late $A_j$, by the last estimate in §1. Consequently **every infinite subunion is connected and dense in $L$**. Density follows immediately. In a separation, each connected arc lies on one side and one side contains infinitely many arcs. That side would be dense in the subunion and relatively closed there, a contradiction.

Partition the indices into countably many infinite sets and call the corresponding unions $D_0,D_1,\ldots$. They are pairwise disjoint, connected, dense in $L$ and each has cardinality continuum.

Take $E=[0,\infty)\times\{0\}$. Reserve the middle-thirds Cantor set $Z$ in the unit subinterval of $E$, and another disjoint Cantor set $Z'$ in $[2,3]\times\{0\}$. Enumerate the bounded open subintervals of the positive ray with positive rational endpoints as $J_1,J_2,\ldots$. In each $J_i$ choose a Cantor set $X_i$ disjoint from both reserved sets and the earlier choices. This is possible since finitely many closed nowhere dense sets leave room for a subinterval.

Choose bijections $Z\to C$ and $X_i\to D_i$ for $i\ge1$. Complete their union to a bijection $b:E\to L$ by matching the remainders. Each remainder has cardinality continuum since they contain $Z'$ and $D_0$, respectively, and each is a subset of the plane. Every nondegenerate interval in $E$ contains some $J_i$, so its image contains $D_i$ and is contained in $L$. A set between a connected set and its closure is connected. As connected subsets of a ray are intervals, $b$ preserves connectedness.

## 3. Gluing and the inverse witness

On the complement of $E$ in the plane, use polar coordinates $r>0$ and $0<\theta<2\pi$ cut along the positive ray. Define
$$
v=\sqrt r\sin(\theta/2),\qquad u=\sqrt r\cos(\theta/2),\qquad
\Psi(x,y)=\left(\frac{u}{\sqrt{1+u^2}},\frac1v\right).
$$
This is a homeomorphism onto $S$. The inverse sends $(a,t)$ to $(u^2-v^2,2uv)$ with $u=a/\sqrt{1-a^2}$ and $v=1/t$. Furthermore $v=\sqrt{(\sqrt{x^2+y^2}-x)/2}$ extends continuously to the whole plane and vanishes precisely on $E$.

Define $F=b$ on $E$ and $F=e\circ\Psi$ elsewhere. The images $L$ and $U$ are complementary, giving a bijection. For every $p\in L$, open neighborhood $O$ of $p$ and point $z\notin E$, §1 gives an arbitrarily large $T$ for which $e(I\times\{T\})\subset O$. Take $T>1/v(z)$. Then
$$
N=\{w:v(w)<1/T\}
$$
is an open neighborhood of $E$ omitting $z$. Its frontier is contained in the level $v=1/T$, hence its image is contained in $O$.

Let $Y$ be any connected set meeting both $E$ and its complement. Suppose $F(Y)$ admits a separation $P,Q$. There must be $x\in Y\cap E$ and $z\in Y\setminus E$ whose images are on opposite sides, since otherwise all pairs across the two pieces would have their images on the same side. Relabel so $F(x)\in P$ and $F(z)\in Q$. Take an open $O$ with $F(x)\in O$ and $O\cap F(Y)\subset P$. Choose $N$ as above for $p=F(x)$ and $z$. The set
$$
A=\{y\in Y\setminus N:F(y)\in Q\}
$$
contains $z$ and omits $x$. It is relatively closed in $Y$ by continuity on $Y\setminus N$ and relative closedness of $Q$ in $F(Y)$. It misses the frontier of $N$, so replacing $N$ by its closure does not change $A$. Continuity on the open part $Y\setminus\overline N$ and relative openness of $Q$ now make $A$ relatively open in $Y$, a contradiction. Subsets entirely in one piece were handled by continuity or §2.

Finally $C$ is connected while $F^{-1}(C)=Z$ is disconnected. This refutes the universal assertion already for $n=2$. The ordinary coordinate identification with the two-dimensional Euclidean space used in the source is a homeomorphism, so it transfers the witness in both directions. The choice of arbitrary bijections requires no regularity assumption in the source predicate.

## Existing Lean proof and upstream status

On 15 December 2026, [Formal Conjectures PR 9147](https://github.com/google-deepmind/formal-conjectures/pull/9147) was already open. It proposes changing the original universal statement to its negation and links [Mira Leung's proof at e9d5fe0](https://github.com/miraleung/formal-conjectures-proofs/tree/e9d5fe02a609187db84fd7e2d27c0199b09d4fd0/mo-235893). An independent comparison with the source files found that the external project's `Defs.lean` uses the same connected-image predicate, and that `Solution.lean` and the final theorem of `Mathoverflow235893/Proof.lean` target precisely this negation. The latter conjugates a counterexample on the Cartesian plane by a homeomorphism with two-dimensional Euclidean space.

The external author reports verification under Lean 4.35.0-rc2 with the standard foundational axioms. The statement-only challenge includes a placeholder. The actual proof file and solution wrapper contain no such marker. This checkpoint inspected those sources, without rerunning the external build or comparator. The uploaded snapshot's original category was still open. A duplicate pull request is unnecessary.
