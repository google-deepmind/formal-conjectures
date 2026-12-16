# 294 · When exactly do all translations work?

[Indexed statement](../../catalog/Paper/294.md) · [Lean source](Cyclic48.lean) · [Previous cyclic approach](../042/262.md)

**Partial result.** For a fixed injective labeling into the host with q vertices, the file proves *both* of the following characterizations.

* The q translates of the labeled adjacency relation are pairwise disjoint exactly when all oriented edges have different directed gaps.
* The translates cover every ordered pair of distinct host vertices exactly when each nonzero gap occurs. This second equivalence does not need injectivity.

These criteria apply to a single orbit under cyclic rotations. The [indexed problem](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/RingelConjecture.lean#L45-L51) permits arbitrary embeddings that need not come from rotations. The converse about one orbit does not imply a converse about arbitrary decompositions.

## Calculation

Use actual vertices in Fin q. Define $r_i(x)$ to be $i+x$ if below q and $i+x-q$ otherwise. Define $d(x,y)$ to be $y-x$ for $x\le y$ and $q+y-x$ otherwise. The file verifies injectivity in both arguments of rotation, commutativity of rotations, and $r_{d(x,y)}(x)=y$. Therefore rotating both endpoints preserves the gap. A start and a gap determine the endpoint.

Given two labeled edges of equal directed gap, translate their starts to the same point. Then the endpoints agree. Disjointness forces the translations to have the same index, so injectivity recovers equal oriented source edges. Conversely, if the same host edge occurs in two translated copies, invariance gives equal source gaps. Uniqueness forces the same oriented edge. Equality of its translated start then forces equal indices.

For coverage, the host pair $(0,d)$ demands a source edge with gap d. Conversely at $(x,y)$ choose a source edge with gap $d(x,y)$ and align its start to x. This also aligns its end to y.

## Bridge to graphs

Take E to be the adjacency relation of a simple graph and $q=2n+1$. Every labeled image is symmetric and irreflexive, by symmetry and injectivity. The predicate Image expresses adjacency of the graph mapped along the embedding. Any common unordered edge can be given the same orientation in each image by symmetry. Thus Apart gives edge-set disjointness and Covers gives adjacency of every distinct pair in the supremum. The other inclusion follows from irreflexivity.

In a graph with n edges there are exactly $2n$ oriented edges. An injection into the nonzero gaps is therefore onto. When n is zero there are no gaps to realize, and the one-vertex tree fits in the singleton host. At positive n, repeated gaps can obstruct an individual placement. For instance the three-vertex path labeled $0,1,2$ modulo five repeats gap one. The shift by one shares the edge from one to two with the original. Relabeling the path $0,1,3$ gives gaps one and two and their negatives, so the same tree passes both tests.

**Scope.** Lean 4.16.0 compiled eleven theorems with Std. The named axiom lists contain only propext and Quot.sound. The graph API identifications and finite cardinality argument above are written. The theorem decomposition assumes both gap conditions. Producing the required labeling for every tree remains open in this approach.
