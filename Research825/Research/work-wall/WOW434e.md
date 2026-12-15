# 434e (694) holds

[The pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/WrittenOnTheWallII/GraphConjecture434e.lean) uses the maximum induced minimum degree of the complement and the greatest distance to the set of centers. This is a written proof. No priority claim is made.

Let $G$ be a finite connected simple graph on $n>3$ vertices. Write $H=\overline G$, $d=\max_{\varnothing\ne W\subseteq V}\delta(H[W])$, $i$ for the least cardinality of a maximal independent set of $G$, $r$ for its radius, $C$ for its center and $e=\max_x d_G(x,C)$. We have $e\le r$. Every maximal clique of $H$ has at least $i$ vertices, so $d\ge i-1$. We prove $i+e\le d+2$.

## When $d=i-1$

Every maximal clique of $H$ has exactly $d+1$ vertices. Every vertex of $H$ has degree at least $d$ and some vertex has degree exactly $d$. For each vertex $u$ of degree $d$ in $H$, its closed neighborhood in $H$ is a clique. Thus the vertices outside the closed neighborhood of $u$ in $G$ form an independent set in $G$. By connectedness, each has a neighbor adjacent to $u$ in $G$. Hence $u$ has eccentricity at most two.

Suppose $e\ge2$. Then $r=2$, and the vertices of $H$ of degree $d$ are centers of $G$. Take $x$ of distance at least two from every center. Set $Y=N_G(x)$, $Z=N_H(Y)\setminus Y$, and $B=V\setminus (\{x\}\cup Y\cup Z)$, where $N_H(Y)$ denotes the union of open neighborhoods. In particular $x\notin Z$. Every member of $Y$ has $H$-degree at least $d+1$ because none is a center.

For each $y\in Y$, choose a vertex $a_y$ at distance at least three from $y$ in $G$. It must belong to $Z$ as $x$ and all of $Y$ are within distance two of $y$ and every vertex of $B$ is adjacent to every vertex of $Y$ in $G$. Put $A=\{a_y:y\in Y\}$. Each $a_y$ is adjacent in $H$ to $x$ and all of $B$, since they are neighbors of $y$ in $G$.

We claim that any $a\in A$ and $z\in Z$ with $a\ne z$ are adjacent in $H$. Otherwise take a maximal $H$-clique $L$ containing $x,z$. Then $a\notin L$. Consider $H[Y\cup Z\cup L]$.

* Each member of $Y$ retains all its $H$-neighbors.
* Every vertex of $Z$ belongs to a maximal $H$-clique containing its edge to some $y\in Y$. This clique is contained in $Y\cup Z$. It gives $d$ neighbors, with $x$ an additional neighbor.
* Each member of $L\setminus(Y\cup Z)$ lies in $B\cup\{x\}$, so it has its $d$ neighbors in $L$ and also $a$.

This contradicts the definition of $d$ and proves the claim.

For every $y\in Y$, the claim implies $\varnothing\ne N_G(a_y)\subseteq Y$ by connectedness. Choose an inclusion-minimal nonempty $P\subseteq Y$ with $N_G(a_p)\subseteq P$ for each $p\in P$. Such a set exists since $Y$ qualifies. The union of these neighborhoods is itself a nonempty subset of $P$ satisfying the same condition. Thus
$$P=\bigcup_{p\in P}N_G(a_p).$$
Set $A'=\{a_p:p\in P\}$. Then $A'\subseteq N_H(P)$ since $p$ and $a_p$ are adjacent in $H$.

Consider $H[P\cup N_H(P)]$. Each member of $P$ retains all its $H$-neighbors. Every $w\in N_H(P)\setminus P$ belongs to $(Y\setminus P)\cup Z$, so it is adjacent in $H$ to all members of $A'$ other than itself. Choose $p\in P$ adjacent to $w$ in $H$. A maximal $H$-clique containing $p,w$ lies in $P\cup N_H(P)$. By the union identity choose $a\in A'$ adjacent to $p$ in $G$. Then $a\ne w$, and $a$ lies outside that clique. Thus $w$ has the $d$ neighbors in the clique and the extra neighbor $a$. The induced subgraph has minimum degree at least $d+1$, a contradiction. This proves $e\le1$ when $d=i-1$.

## When $d\ge i$

The conclusion is immediate if $e\le2$. Now suppose $e\ge3$. Take a vertex $v$ of maximum degree $\Delta$ in $G$ and let $F=G[V\setminus N_G[v]]$. Write $t$ for the minimum vertex cover size of $F$. Its independence number is $|V(F)|-t$. Every maximal independent set of $F$ becomes a maximal independent set of $G$ on adjoining $v$. Thus
$$i\le n-\Delta-t\le d+1-t,$$
since $\delta(H)=n-1-\Delta$. Equality in the first inequality implies that $F$ is well-covered, meaning that all its maximal independent sets have the same size.

Take a spanning tree $T$ of $G$ containing the star at $v$ with all its $\Delta$ edges. Write $D$ for the tree diameter in edges. A diameter path intersects the star in a contiguous subpath of at most three vertices, possibly empty. Deleting the star from this path leaves at most two paths in $F$. A path of order $s$ needs at least $\lfloor s/2\rfloor$ vertices of any vertex cover. These paths therefore have at most $2t+2$ vertices in total. Hence $D\le2t+4$. By the elementary tree center theorem, the radius of $T$ is $\lceil D/2\rceil$, and its central vertices are the middle vertices of a diameter path. Therefore
$$e\le r\le\lceil D/2\rceil\le t+2.$$

If $i+e>d+2$, integrality forces $i=n-\Delta-t=d+1-t$ and $e=r=\lceil D/2\rceil=t+2$. In particular $F$ is well-covered and $t\ge1$. Every center of $T$ is a center of $G$ because distances do not increase when edges are added and the radii agree. If $D=2r-1$, deleting the middle edge partitions the tree into two rooted trees of heights at most $r-1$ at the two centers. Thus $e\le r-1$, impossible. So $D=2t+4$.

Consequently exactly $2t+2$ vertices of the diameter path remain outside the star. They form at most two paths in $F$. At most one path can be a singleton, since $t\ge1$. Thus $F$ has at least $2t+1$ nonisolated vertices.

For completeness, every finite well-covered graph with vertex cover number $t$ has at most $2t$ nonisolated vertices. Remove the isolates, preserving well-coveredness and $t$, and choose a maximum independent set $I$ in the remaining graph. Its complement has size $t$. If $|I|>t$, take an inclusion-minimal $X\subseteq I$ with $|N(X)|<|X|$. Choose a maximal independent set $J$ containing a member of $N(X)$, possible because there are no isolates. Then $X\cap J$ is a proper subset of $X$. By minimality and independence,
$$|N(X)\cap J|\le |N(X)|-|N(X\cap J)|<|X|-|X\cap J|.$$
Removing $N(X)\cap J$ from $J$ and adjoining $X$ gives a larger independent set, contradicting well-coveredness. Hence $|I|\le t$ and the claimed bound follows.

Applied to $F$, this contradicts the preceding lower bound. This proves the inequality in all cases.

## Independent numerical tests

[diameter.py](diameter.py) exhausts the 27,470 connected labeled simple graphs on four to six vertices. It checks rows 669, 693 and 694 by direct subset enumeration. This gives a separate check on the definitions and small cases. The preceding argument covers arbitrary finite orders.
