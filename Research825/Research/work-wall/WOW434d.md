# Entry 693 · The bound in terms of peripheral components

This argument follows [Ryan Bethencourt's proof](https://github.com/rbethencourt/wowii-434d-proof) cited in [PR 10540](https://github.com/google-deepmind/formal-conjectures/pull/10540). Here is a derivation using an explicit vertex set. The accompanying local replay enumerates small graphs. The external Lean development has not been rebuilt here.

Let $B$ be the set of vertices of maximum eccentricity. Choose one member of $B$ in each connected component of the graph induced on $N[B]$. This is possible because each vertex of that subgraph either belongs to $B$ or has a neighbor there in $B$. Write $P$ for the resulting set. The closed neighborhoods of different members of $P$ are disjoint and no edge runs between them. Each member of $P$ has at least one neighbor.

For $v$ outside $N[P]$ define $L(v)=\{p\in P:N(p)\subseteq N(v)\}$. Delete precisely those vertices outside $N[P]$ for which $|L(v)|\ge 2$. Denote the retained set by $S$. Pick $u$ of largest degree in $G[S]$ and let $R=S\setminus N[u]$. The minimum degree of the complement induced on $S$ is $|R|$, hence $|R|\le d$, where $d$ is the degeneracy of the complement.

At least $|P|-1$ vertices $p$ of $P$ lie in $R$ with a neighbor in $R$. In fact, if $u\in N[P]$, then all closed neighborhoods except the one containing $u$ survive intact. Otherwise all of $P$ remains and only the members of $L(u)$ lose all their neighbors. At most one is lost by the choice of $S$.

Write $J$ for these surviving representatives. For each $p\in J$ select one neighbor in $R$. The selected vertices are independent because they lie in different components of $G[N[B]]$. Extend them to a maximal independent set $I$ in $R$. It avoids every member of $J$. Then $I\cup\{u\}$ is independent and dominates $S$. Each deleted vertex $v$ sees the selected neighbor of some $p\in L(v)\cap J$, since only one representative at most lies outside $J$. This establishes domination of the entire graph and yields

$$i(G)\le 1+|I|\le 1+|R|-|J|\le d+2-|P|.$$

As $|P|$ is the number of components in the question, this proves the required inequality.
