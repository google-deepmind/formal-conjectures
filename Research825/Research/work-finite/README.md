# Two published counterexamples in the arXiv collection

The identifiers below follow the original order in the 825-entry archive. Both conjectures are false. The underlying examples were published previously. These checks reproduce the conclusions independently and make no claim of discovery.

## 765 · Uniqueness of minimum-surface integral boxes

[Source statement](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean) · [Question of Rotgé and Tenenbaum](https://arxiv.org/abs/2602.02349) · [Existing upstream PR 8687](https://github.com/google-deepmind/formal-conjectures/pull/8687)

Take volume V = 3,232,819,590 and dimension 3. Robert Smith's two sorted triples are (1183, 1617, 1690) and (1274, 1365, 1859). Both have product V. Both have half-surface M = 6,644,911. The [literature record, section 1](https://certxiv.org/abs/certxiv:2612.00057/infinitely-many-squarefree-volumes-with-nonunique-minimum-surface-integral-boxes) identifies the example and earlier disproofs.

For a competing sorted positive triple a ≤ b ≤ c with ab + ac + bc < M, we would have bc < M. If a < 480, then V = a(bc) ≤ 480M < V, which is impossible. Also b² ≤ bc < M < 2580². Thus a and b are divisors of V in [480, 2580). The Lean sieve gives all 34 such divisors. The certificate checks every ordered pair from this list for which ab divides V. With c = V/(ab), all pairs have half-surface at least M. No smaller surface is possible, so both exhibited triples attain the minimum.

The quantifier over all dimensions fails at dimension three. The original domain then becomes `Fin 3 → Fin (V + 1)`. The positivity and monotonicity conditions are exactly the pointwise inequalities used in `admissible`. Expanding the product of the three entries gives abc. The products obtained by erasing indices 0, 1, 2 are bc, ac, ab respectively. This is the expression in `halfSurface`. The two tuples differ at index 0. Hence no unique minimizer exists in the source formulation.

`Box765.lean` checks the concrete counterexample over natural triples and over the bounded Fin tuple type, including every lower bound. It uses Lean 4.16.0 and Std, with the three-term sum and product written out. The correspondence to the upstream general finite sums and products is the written argument above. This file does not import the upstream project. Both checked refutations depend only on `propext` and `Quot.sound`.

An independent Python enumeration checks all triples at this volume and at the [second published volume](https://mathdiscoveries.org/results/integral-box-uniqueness-refutation). The enumeration is exhaustive because a³ ≤ V and b² ≤ V/a. Once a and b are chosen the last side is forced.

## 757 · TxGraffiti conjecture 3

[Source statement](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Arxiv/2507.17780/3.lean) · [Original paper](https://arxiv.org/abs/2507.17780) · [Existing upstream PR 7661](https://github.com/google-deepmind/formal-conjectures/pull/7661) · [Another upstream PR 8632](https://github.com/google-deepmind/formal-conjectures/pull/8632)

The graph is the [order-48 example](https://github.com/ipitchford/txgraffiti-order48-successor/blob/46a53247cedfcba35b0e2b59474d0099eb962b36/counterexample.edgelist) of the anonymous release contributors, version 0.1.0-candidate. The [data dedication is CC0](https://github.com/ipitchford/txgraffiti-order48-successor/blob/46a53247cedfcba35b0e2b59474d0099eb962b36/LICENSE.md). The verification code was written for this reproduction.

The 72 listed edges form a simple graph with all degrees equal to 3. The 15 pair edges {2i, 2i+1}, for 0 ≤ i < 15, constitute a matching. Every edge touches the first 30 vertices, so no additional edge can be added. The saturation number is at most 15.

For the independent domination number, maintain U, the set of vertices not yet dominated by chosen vertices. Exactly the vertices in U can be added while preserving independence. For a pivot v in U, a successful completion must contain some w in U intersected with the closed neighborhood of v. Branch on every such w and remove its closed neighborhood from U. The budget drops by one. Empty U succeeds. A set of more than four times the remaining budget cannot be covered because each closed neighborhood has size four. These rules exhaust all possible completions by induction on the budget. The chosen pivot minimizes the branch count. Caching by the pair of U and budget preserves the result.

The verifier rejects budget 15 in 4,232 distinct states and checks an independent dominating set of size 16. Thus i(G) = 16 > 15 ≥ μ*(G), contradicting the universal inequality. This is a finite exhaustive Python check. No local Lean proof of this graph computation is claimed.

## Replay

Run from this directory with Lean 4.16.0 and Python 3.11 or later.

~~~sh
lean Box765.lean
python3 check_boxes.py
python3 graph757.py
~~~

The file `verification.txt` records output from the local runs.
