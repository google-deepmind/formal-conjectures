# 279 · Tagged sums and simultaneous escape

[Indexed question](../../catalog/Paper/279.md) · [Lean source](Search45.lean) · [Pinned definitions](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/PudlakFiniteDomainConjectures.lean#L86-L111)

**Structural result.** Under explicit closure hypotheses on the computational model, the following statements are equivalent.

1. No total search problem is complete.
2. Every problem $T$ has a strict extension of the form $T\oplus S$. Here strict means that $T$ reduces to the sum and the sum does not reduce to $T$.
3. For every nonempty finite family of target problems there exists one total search problem reducing to none of them.

The file proves the equivalences. Producing the escape required in the third statement remains open.

## Why the length check matters

The instance of a tagged sum starts with a bit selecting a component, followed by its instance. The empty string selects the first problem on the empty string. At total length $n$, use the external witness bound $p_S(n)+p_T(n)$. Monotonicity suffices for totality. The sum verifier **also** checks the selected component’s length bound at the length of the untagged input.

For example, let both verifiers accept everything and use constant bounds zero and one. Both problems are total. With only the external bound a one-bit witness would be accepted on the left branch, although the left problem requires the empty witness. The identity decoder would therefore fail. The inner check rules out this witness for every reduction into the sum.

## Proof

Write $S\le T$ for bounded search reduction. Given $S\le T$ via $(f,u)$ and $T\le U$ via $(g,v)$, the composite uses $g(f(x))$ and $u(x,v(f(x),y))$. The length conclusion of the second reduction supplies the necessary length premise of the first.

Each component embeds into the sum by prepending its tag and returning the witness unchanged. Given reductions from both components to $U$, select the encoder and decoder on the tag and feed them the untagged input. Thus `joinLaw` gives

$$
S\oplus T\le U \quad\Longleftrightarrow\quad S\le U\ \text{ and }\ T\le U.
$$

If no problem is complete, choose $S$ that fails to reduce to $T$. Then $T\oplus S$ is a strict extension, by the right component embedding and transitivity. For a finite family take its iterated tagged sum. A strict extension of this aggregate cannot reduce to any family member, since such a reduction would also give one to the aggregate. Conversely, a singleton family already excludes a complete problem.

## Scope of the Lean check

The file uses the original bit strings, Boolean relations, totality quantifiers and bounded witness implications. It quantifies over a model of admissible programs and bounds. Its hypotheses cover nondecreasing bounds closed under addition, prepend and projection, the two compositions above, finite branching on a leading bit, and polynomial length checks. The usual computational rationale is that a fixed polynomial can be evaluated in polynomial time, a fixed finite branch selects one routine, and each intermediate output has polynomial length. Instantiating these closure fields with the upstream machine encoding and polynomial type remains a separate proof obligation.

The result concerns each fixed finite family. A variable-size list of arbitrary verifier programs would require a uniform runtime bound and a guarantee of totality for each admitted code. The finite argument supplies neither.

Lean 4.16.0 with Std compiled `lean Search45.lean`. All nine named lemmas were checked. Their axiom lists contain only propext, Quot.sound and Classical.choice. No separation of complexity classes is asserted.
