# 075 · A sharp relative-density threshold for filling the span

[Main note](075.md) · [Signature](../../catalog/GreensOpenProblems/075.md) · [Lean source](Batch14.lean)

**Partial, written, with the packing step verified in Lean.** Let A be a nonempty subset of the binary vector space of dimension n. Choose an element a of A, put B = A + a and let H be its linear span. If
$$
512 |A| > 3 |H|,
$$
then $10A = H$. This proves the indexed conclusion with $C=1$ throughout this regime. Indeed, $10A=10B$ since adding a ten times gives zero. The coset representative can be zero and
$$
\dim H \ge \log_2 |A| = n-\log_2(1/\alpha).
$$
This includes dimension zero. The threshold concerns equality with the entire translated span, a stronger requirement than the indexed coset condition.

## Why twelve letters suffice

Because $0\in B$, iterated sumsets of B increase by inclusion. If $12B=10B$ then $11B=10B$, hence $10B$ is closed under translation by every element of B and equals H. Otherwise choose $x\in 12B\setminus10B$, represented by letters $b_1,\ldots,b_{12}$ from B.

For each even subset S of the twelve positions put $b_S=\sum_{i\in S} b_i$. There are $2^{11}=2048$ masks, since the last bit is determined by the other eleven. Form the incidence table with rows indexed by S, columns by $y\in H$ and entries testing $y\in b_S+B$. Each row has $|A|$ hits by translation.

If distinct S and T have a common hit, $b_{S\triangle T}$ is the sum of two elements of B. A symmetric difference of size at least four would let us replace those letters in x by two, using at most ten letters in total. Pad by zeros if needed. This contradicts the choice of x. Thus masks sharing a hit have distance exactly two.

## Counting the columns

In a nonempty column, fix one incident mask R. Each remaining incident mask S gives a different pair $S\triangle R$. Any two of these pairs intersect, since disjoint pairs would give distance four. An intersecting family of pairs from twelve positions has size at most eleven. If a common position exists, the opposite endpoints are distinct. Otherwise take a pair $\{u,v\}$ in the family. Some pair avoids u and some pair avoids v. Every pair through u must meet the pair avoiding u, giving at most two choices, and similarly through v. All pairs meet $\{u,v\}$, giving at most four choices in total. This deliberately loose bound in the second case suffices.

Each column therefore has at most twelve hits. Counting both ways gives $2048 |A|\le 12 |H|$, contradicting the strict density hypothesis.

**Sharpness.** In dimension eleven take zero and the eleven standard basis vectors. H is the full space, the density is exactly $3/512$, and $10A$ consists precisely of the vectors of weight at most ten. A coordinate hyperplane still lies in $10A$, so this is not a counterexample to Green 50. Direct products with any full binary vector space preserve the equality case.

## Verification boundary

Run `lake env lean batches/014/Batch14.lean` from the project root. Under Lean 4.16.0 all twelve named declarations passed `#print axioms` with dependencies contained in `propext`, `Quot.sound` and `Classical.choice`. The theorem `Batch14.mask_bound` takes a list of 2048 distinct row labels, twelve Boolean coordinates per label, a column list and a Boolean incidence test. It assumes equal row counts and the distance-two condition for distinct rows sharing a column. It proves the exact integer inequality by the pair argument and double counting. The construction from binary sumsets, the verification of these hypotheses for that construction, the logarithmic comparison and the example above are written arguments. The Mathlib statement has not been compiled here. No priority claim is intended.

The first remaining mathematical issue is the sparse relative-density regime. Failure of full span at the threshold does not exclude large subspaces. One possible next step is to study the stabilizer of $10B$ in H and bound the largest subspace in the resulting quotient.
