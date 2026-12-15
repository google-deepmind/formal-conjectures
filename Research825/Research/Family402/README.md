# Entry 691 · A family with unbounded violation of WOW II 402

The [proposed inequality](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/WrittenOnTheWallII/GraphConjecture402.lean) fails by an arbitrarily large factor. Earlier proposals already give counterexamples, see [PR 10214](https://github.com/google-deepmind/formal-conjectures/pull/10214) and [PR 10549](https://github.com/google-deepmind/formal-conjectures/pull/10549). No priority claim is intended.

## Construction

Fix an integer $r\ge1$ and set $m=2r+2$. Start with an edge $uv$ and two nonadjacent vertices $z,w$ each joined to both $u$ and $v$. At each hub $u,v$ add $r$ disjoint private pairs, with an edge joining the two members of each pair. Join both members to their hub. For each hub add $m$ further vertices, each adjacent exactly to that hub and to $z,w$. These are all the edges.

The graph is simple, connected and has $4+4r+2m=8r+8$ vertices. Hub, special, private and further vertices have degrees $4r+5$, $4r+6$, $2$ and $3$, respectively. The minimum-degree vertices induce disjoint edges, with no isolates. Every vertex has zero or two neighbors in the maximum-degree set $\{z,w\}$. The hubs totally dominate the graph, and a singleton cannot totally dominate a loopless graph. Thus the proposed upper bound equals $2(0+0+2)=4$.

## Exact value

Let $D$ be a 2-dominating set. At one hub, if the hub is selected, at least one tip of every private pair must be selected. If the hub is absent, both tips of each pair are required. The cost on each side is at least $r+1$ since $2r\ge r+1$. If neither special vertex and no further vertex is selected, a further vertex sees at most one member of $D$. This forces at least one more choice. We get $|D|\ge 2r+3$.

Equality follows by choosing both hubs, $z$ and one tip per pair. Every unchosen tip sees its partner and its hub, $w$ sees both hubs, and each further vertex sees its hub and $z$. Therefore the ratio of the two sides equals $(2r+3)/4$, which tends to infinity.

## Checks

[Counting.lean](Counting.lean) encodes the two sides by lists of Boolean pairs and proves the lower bound and its arithmetic attainment. The premise about a positive exterior count follows from the further-vertex argument above. The adjacency and degree calculation and the translation to the upstream graph invariants are written arguments. [verify.py](../work-referee/verify.py) separately checks all 65,536 subsets at $r=1$.
