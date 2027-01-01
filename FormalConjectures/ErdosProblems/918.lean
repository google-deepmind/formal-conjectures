/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 918

*References:*
- [erdosproblems.com/918](https://www.erdosproblems.com/918)
- [ErHa68b] Erdős, P. and Hajnal, A., On chromatic number of infinite graphs. (1968), 83--98.
- [Er69b] Erdős, P., Problems and results in chromatic graph theory. Proof Techniques in Graph Theory (Proc. Second Ann Arbor Graph Theory Conf., Ann Arbor, Mich., 1968) (1969), 27-35.
- [Ba84] Baumgartner, J. E., Generic graph construction. J. Symbolic Logic (1984), 234--240.
- [FoLa88] Foreman, M. and Laver, R., Some downwards transfer properties for $\aleph_2$.
  Adv. in Math. (1988), 230--238.
- [LaRi19] Lambie-Hanson, C. and Rinot, A., Reflection on the coloring and chromatic numbers.
  Combinatorica (2019), 165--214. [arXiv:1708.06929](https://arxiv.org/abs/1708.06929)
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal

namespace Erdos918

/-- Is there a graph with $\aleph_2$ vertices and chromatic number $\aleph_2$ such that every
subgraph on $\aleph_1$ vertices has chromatic number $\leq\aleph_0$?

Baumgartner [Ba84] showed that it is consistent with GCH that such a graph exists. Foreman and
Laver [FoLa88] showed, starting from a huge cardinal, that it is consistent with GCH that no such
graph exists; see also [LaRi19, Section 2.1]. So the question is **independent of ZFC** if a huge
cardinal is consistent. The first question of Problem 919 (`Erdos919.erdos_919`) is equivalent to
this one, see `Erdos919.erdos_919.variants.iff_erdos_918_i`. -/
-- Formalisation note: source material [ErHa68b] uses only induced subgraphs
@[category research open, question, AMS 5]
theorem erdos_918.parts.i :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ 2 ∧ G.chromaticCardinal = ℵ_ 2 ∧
      ∀ (W : Set V) (_ : #W = ℵ₁), (G.induce W).chromaticCardinal ≤ ℵ₀ := by
  sorry

/-- Is there a graph with $\aleph_{\omega+1}$ vertices and chromatic number $\aleph_1$ such that
every subgraph on $\aleph_\omega$ vertices has chromatic number $\leq\aleph_0$?

The answer is yes: DotCSV gave a Lean proof, registered as
[PALOMAR-2026-12-22-000193](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000193). -/
-- Formalisation note: `ω` here is `Ordinal.omega0`, from `open scoped Ordinal`, as in 623.lean.
-- It is the fixed first infinite ordinal, not a variable: `variants.erdos_hajnal` settles every
-- finite `k` under GCH, and `ℵ_ω` is the limit of that family, so this asks the single next case.
@[category research solved, question, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000193"]
theorem erdos_918.parts.ii :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal ≤ ℵ₀ := by
  sorry

/-- Is there a graph with $\aleph_2$ vertices and chromatic number $\aleph_2$ such that every
subgraph on $\aleph_1$ vertices has chromatic number $\leq\aleph_0$?

This is equivalent to `erdos_918.parts.i`, so the independence result recorded there applies here
too. -/
-- Formalisation note: for the `≤ ℵ₀` direction this is the same question as `parts.i`, not a
-- separate one. Every subgraph on `W` is contained in the induced subgraph on `W`, so its
-- chromatic cardinal is no larger; and the top subgraph induced on `W` has `coe` equal to
-- `G.induce W`. So the two quantifications are equivalent and the answers cannot differ. The
-- `= ℵ₀` pair below is genuinely different, because an edgeless subgraph has chromatic
-- cardinal `1`, and that is the source's own reason for the impossibility there.
@[category research open, question, AMS 5]
theorem erdos_918.variants.all_subgraphs.parts.i :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ 2 ∧ G.chromaticCardinal = ℵ_ 2 ∧
      ∀ (H : G.Subgraph) (_ : #H.verts = ℵ₁), H.coe.chromaticCardinal ≤ ℵ₀ := by
  sorry

/-- Is there a graph with $\aleph_{\omega+1}$ vertices and chromatic number $\aleph_1$ such that
every subgraph on $\aleph_\omega$ vertices has chromatic number $\leq\aleph_0$?

The answer is yes: DotCSV gave a Lean proof, registered as
[PALOMAR-2026-12-22-000193](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000193). -/
@[category research solved, question, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000193"]
theorem erdos_918.variants.all_subgraphs.parts.ii :
    ∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
    ∀ (H : G.Subgraph) (_ : #H.verts = ℵ_ ω), H.coe.chromaticCardinal ≤ ℵ₀ := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- A question of Erd\H{o}s and Hajnal [ErHa68b], who proved, assuming the generalized continuum
hypothesis, that for every finite $k \geq 1$ there is a graph with chromatic number $\aleph_1$ and
$\aleph_k$ vertices where each subgraph on less than $\aleph_k$ vertices has chromatic number
$\leq \aleph_0$. -/
-- Formalisation note: the source is missing the assumption that the graph have ℵₖ vertices
-- which can be found in [ErHa68b, Corollary 1]. That corollary assumes the generalized continuum
-- hypothesis, stated here as `2 ^ c = Order.succ c` for every infinite cardinal `c`.
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/82c9238052cac467baaf930d5dbe8ae6191a574c/erdos-918/Solution.lean#L56"]
theorem erdos_918.variants.erdos_hajnal (hGCH : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = Order.succ c)
    (k : ℕ) (hk : 0 < k) : ∃ (V : Type u) (G : SimpleGraph V),
    #V = ℵ_ k ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W < ℵ_ k), (G.induce W).chromaticCardinal ≤ ℵ₀ := by
  sorry

/-- In [Er69b] the questions are stated with $= \aleph_0$ rather than $\leq\aleph_0$. This is
a likely typo since it can be shown that no such graph exists in this case.

This is the first question with induced subgraphs. -/
-- Formalisation note: the source states the impossibility for general subgraphs, in a
-- parenthetical, "assuming subgraph and not induced subgraph was intended". It does not
-- assert it for induced subgraphs, and the argument for the general case does not carry
-- over: an induced subgraph on `W` has chromatic cardinal at least that of any subgraph
-- on `W`, so the edgeless-subgraph argument is unavailable here.
@[category textbook, AMS 5, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/82c9238052cac467baaf930d5dbe8ae6191a574c/erdos-918/Solution.lean#L62"]
theorem erdos_918.variants.eq_aleph_0.parts.i :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ 2 ∧ G.chromaticCardinal = ℵ_ 2 ∧
      ∀ (W : Set V) (_ : #W = ℵ₁), (G.induce W).chromaticCardinal = ℵ₀ := by
  sorry

/-- In [Er69b] the questions are stated with $= \aleph_0$ rather than $\leq\aleph_0$. This is
a likely typo since it can be shown that no such graph exists in this case.

This is the first question with all subgraphs. -/
@[category textbook, AMS 5, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/82c9238052cac467baaf930d5dbe8ae6191a574c/erdos-918/Solution.lean#L67"]
theorem erdos_918.variants.eq_aleph_0_all_subgraphs.parts.i :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ 2 ∧ G.chromaticCardinal = ℵ_ 2 ∧
      ∀ (H : G.Subgraph) (_ : #H.verts = ℵ₁), H.coe.chromaticCardinal = ℵ₀ := by
  sorry

/-- In [Er69b] the questions are stated with $= \aleph_0$ rather than $\leq\aleph_0$. This is
a likely typo since it can be shown that no such graph exists in this case.

This is the second question with induced subgraphs. -/
-- Formalisation note: the source states the impossibility for general subgraphs, in a
-- parenthetical, "assuming subgraph and not induced subgraph was intended". It does not
-- assert it for induced subgraphs, and the argument for the general case does not carry
-- over: an induced subgraph on `W` has chromatic cardinal at least that of any subgraph
-- on `W`, so the edgeless-subgraph argument is unavailable here.
@[category textbook, AMS 5, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/82c9238052cac467baaf930d5dbe8ae6191a574c/erdos-918/Solution.lean#L72"]
theorem erdos_918.variants.eq_aleph_0.parts.ii :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal = ℵ₀ := by
  sorry

/-- In [Er69b] the questions are stated with $= \aleph_0$ rather than $\leq\aleph_0$. This is
a likely typo since it can be shown that no such graph exists in this case.

This is the second question with all subgraphs. -/
@[category textbook, AMS 5, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/82c9238052cac467baaf930d5dbe8ae6191a574c/erdos-918/Solution.lean#L78"]
theorem erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (H : G.Subgraph) (_ : #H.verts = ℵ_ ω), H.coe.chromaticCardinal = ℵ₀ := by
  sorry

end Erdos918
