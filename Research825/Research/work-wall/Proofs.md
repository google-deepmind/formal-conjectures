# Written on the Wall II · graph arguments

The numbers in parentheses are one-based positions in the supplied archive. These are mathematical arguments, with finite computations where specified. No Lean compilation or priority claim is implied. The targets are the [modules at commit 91804c0](https://github.com/google-deepmind/formal-conjectures/tree/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/WrittenOnTheWallII). All graphs below are finite, simple and undirected. Definitions of [domination](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean), [path cover](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/PathCover.lean) and [leaf count](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/SpanningTree.lean) are those of this revision.

The [DeLaVina register](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) is the original collection. The pinned source files for 137, 157 and 169 report prior proof submissions, and those for 392e and 395a report prior counterexample submissions. These records do not describe the submitted arguments in enough detail to compare them with the constructions below.

## 392e, 392f and 395a (687–689) are false

Write $\gamma_2$ for the least size of a set $D$ such that every vertex outside it has at least two neighbors in it. Write $\mu$ for matching number, $A_i$ for the vertices of degree $i$, and $N(S)$ for the union of open neighborhoods of vertices in $S$.

**Block.** Take a complete bipartite graph between $A=\{1,4\}$ and $B=\{2,6\}$. Add a path $5,0,7,3,8$, join 5 to both vertices in $A$, and join 8 to both vertices in $B$. The only contact with the rest of the graph is a single edge from 7 to an external hub $h$. Each block has two vertices of degree two, namely 0 and 3. Their neighborhood union $\{5,7,8\}$ is independent. All other block vertices have degree three.

**Lower bound.** Every 2-dominating set uses at least five vertices of each block, whether or not $h$ belongs to the set. Indeed, at least two vertices of $A\cup B$ must be chosen. With at most one, a missed vertex on the side containing the chosen one (either side if neither contains one) has at most its connector as a chosen neighbor.

Suppose at most four block vertices are chosen. If 7 is chosen, each of $\{0,5\}$ and $\{3,8\}$ must supply a vertex. This leaves room for at most one vertex of $A\cup B$. If 7 is missed, 0 and 3 must both be chosen. Exactly two places remain for $A\cup B$, forcing 5 and 8 to be missed. Splitting the two choices across the two sides fails to dominate the other vertex on either side twice. Taking a whole side leaves the connector of the empty side with just one chosen neighbor. Both cases are impossible.

**One witness for all three statements.** Attach four such blocks to the same $h$. Add two vertices $s,t$ joined to $h$, and give each of $s,t$ fifteen private leaves. There are no other edges. The graph is connected and has 69 vertices. The degree multiplicities are

| Degree | 1 | 2 | 3 | 6 | 16 |
|---|---:|---:|---:|---:|---:|
| Count | 30 | 8 | 28 | 1 | 2 |

Every leaf must belong to $D$, so $\gamma_2\ge30+4\cdot5=50$. Deleting $s,t,h$ leaves four nine-vertex blocks and isolated leaves. At most three matching edges meet the deleted vertices, so $\mu(G)\le 3+4\cdot4=19$. Also $\mu(G[N(A_2)])=0$. The vertices of minimum degree and of modal degree coincide with the thirty leaves. Their neighborhood is $\{s,t\}$, and the vertices with exactly one neighbor in this pair are precisely the leaves. Therefore all three proposed right sides are at most $19+30=49$. For 395a, restricting the matching to the subgraph induced by the nonleaves can only reduce the bound.

For smaller separate witnesses, the same block yields the following constructions. All unspecified edges are absent.

| Claim | Attachments to $h$ apart from the blocks | Blocks | Order | Lower bound | Upper bound on proposed right side |
|---|---|---:|---:|---:|---:|
| 392e | One leaf | 2 | 20 | 11 | 10 |
| 392f | Two supports with two private leaves each | 4 | 43 | 24 | 23 |
| 395a | Fifteen leaves | 2 | 34 | 25 | 24 |

For 392e, deleting the hub bounds the matching by $1+2\cdot4=9$. For 392f the same three-vertex deletion applies as above. For 395a the leaves are the unique mode, since there are fourteen cubic vertices. The remaining nineteen vertices support at most nine matching edges.

## 402 (691) is false

Take adjacent hubs $u,v$ and two nonadjacent vertices $z,z'$ each joined to both hubs. For each hub add two adjacent private neighbors, making a triangle with that hub. Also add four further vertices per hub, each joined to that hub and both $z,z'$. No other edges are present. This connected graph has 16 vertices.

The degrees of the hubs are 9, those of $z,z'$ are 10, and those of the private pairs and further vertices are 2 and 3 respectively. Therefore the minimum-degree induced subgraph has no isolates. Every vertex has zero or two neighbors of maximum degree. The hubs form a total dominating set and no singleton totally dominates a loopless graph. Thus the proposed right side is 4.

Each of the two private triangles must contain at least two selected vertices in a 2-dominating set, by examining the private pair. Four choices would leave each further vertex with at most its hub chosen among its neighbors. Hence at least five are required. The hubs, $z$, and one private neighbor per hub attain five.

## 137 (671) holds

Let $p$ be the path cover number of the complement. It is positive because the vertex set is nonempty. If $p\ge2$, any edge of the connected graph gives an induced path on two vertices, enough for $4/p$. If $p=1$, the complement is connected as well.

Here is a direct proof that a graph and its complement cannot both be connected and have no induced four-vertex path. Induct on the order, starting at two where simultaneous connectivity is impossible. In a connected graph on at least three vertices, remove a leaf $x$ of a spanning tree. The remaining induced graph is connected, so in the absence of an induced four-vertex path its complement is disconnected by induction. Across the resulting complement components all original edges are present. If the full complement is connected, $x$ must have an original nonneighbor in every component. It also has an original neighbor, hence there is one component with both a neighbor and a nonneighbor. Along a complement path in it choose consecutive vertices $a,b$ with $xa$ an original edge and $xb$ absent. Let $c$ be a nonneighbor of $x$ in another component. Then $x,a,c,b$ is an induced path, a contradiction.

## 157 (672) holds

Choose a center maximizing the number of edges within its farthest layer $R$. In the singleton case the claim is immediate. Otherwise take a breadth-first spanning tree rooted at this center. Every member of $R$ is a leaf of the tree. Every degree-one vertex of the graph is a leaf of every spanning tree. A degree-one vertex in $R$ has its only neighbor in the preceding layer. Thus every edge within $R$ joins two nonpendant members of $R$. If there are $q$ such members then $2|E(R)|\le q(q-1)\le q^2$. The tree has at least the number of pendants plus $q$ leaves, which proves the desired inequality.

## 169 (673) holds

Let $L$ be the maximum leaf count. For each root take a breadth-first spanning tree. The even and odd distance classes in the graph are the two parts of this tree. Write their sizes as $E,O$. The degree sum on each side is $n-1$. As every nonleaf has tree degree at least two, $2E-L\le n-1$ and $2O-L\le n-1$. Hence $n+1-L\le 2E\le n-1+L$ for every root. Subtracting the extreme values gives $\max E-\min E\le L-1$.

## 356 (682) holds

Let $d$ be the diameter and $r=\lceil d/2\rceil$. A vertex is adjacent to at most two vertices of a diameter path, since the graph is a tree. Thus a total dominating set has at least $\lceil(d+1)/2\rceil\ge r$ members. The centers are exactly the midpoint or midpoints of the path. Indeed, if a vertex attaches to the path at coordinate $i$ and has distance $a$ from that point, then $a\le\min(i,d-i)$ by maximality of the diameter. This puts every vertex within $r$ of each midpoint, and every other candidate center is farther than $r$ from an endpoint.

For one center, root there. Each nonleaf has a descendant leaf at distance at most $r$. For two centers, remove their joining edge and root each component at its center. Both roots have children since the tree has more than two vertices. Each component has height at most $r-1$ by the distance bound from the opposite center. At each nonleaf select one child. The selected edges partition the vertices into directed paths ending in original leaves. A path of length $t$ has $t$ nonleaves whose distances to their nearest leaves sum to at most $t(t+1)/2\le tr/2$. Summing over the paths proves that twice the average over the nonleaves is at most $r$. In both cases the stated product is at most the total domination number.

## 418b (692) holds

[Lucas Ivers, 12 December 2026](https://aixiv.online/abs/2612.04377) reports an independent [Lean proof](https://doi.org/10.5281/zenodo.25133514). That external formalization has not been run here.

Let $A$ be the minimum-degree vertices and $B=N(A)$. Take a maximal independent set $J$ in $B\setminus A$ and write $S=(B\setminus A)\setminus J$. Extend $J$ greedily to a maximal independent set first outside $A$ and then in the whole graph. This gives an independent dominating set $D$ with $|D\setminus A|\le\alpha(G[V\setminus A])$.

Each vertex of $D\cap A$ having a neighbor in $A$ charges one edge to such a neighbor. These edges lie in $G[B]$ and are distinct by independence. Every remaining vertex of $D\cap A$, constituting a set $U$, has all neighbors in $S$. Also every member of $S$ charges a distinct edge to $J$ by maximality, disjoint from the preceding charges.

If $S$ is empty then $U$ is empty by connectedness. Otherwise $J$ is nonempty. In any minimum cover by $p$ vertex-disjoint paths, a path contains at most one more vertex of $U$ than of $S$. Equality requires the path to alternate strictly between $U$ and $S$ from one end to the other, since neighbors on the path of any vertex of $U$ must be in $S$. A path containing a vertex of $J$ cannot attain equality. Therefore $|U|\le |S|+p-1\le p|S|$, since both factors are positive. Counting the two disjoint types of charged edges gives $|D\cap A|\le p|E(G[B])|$, as claimed.

## Reproduction

Run `python3 verify.py` with assertions enabled. It tests all 126 choices of four vertices in a block with the most favorable external contribution. It computes both domination parameters for 402 and independently checks the matching and 2-domination values for the 20-vertex graph. The larger cases use the proved block bound and exact matching recurrences. All checks use integers.

[Block.lean](Block.lean) checks every one of the 512 membership vectors for the nine-vertex block. Each condition says that twice the vertex's membership bit plus the sum of neighboring bits is at least two. Vertex 7 even receives a free neighbor. The final arithmetic lemma compares the four block bounds plus the leaves to the matching bound. Relating these computations to the graph invariants remains a written proof.
