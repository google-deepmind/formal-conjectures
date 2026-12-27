/-
Copyright 2026 The Formal Conjectures Authors.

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
# Erdős Problem 474

*References:*
- [erdosproblems.com/474](https://www.erdosproblems.com/474)
- [Er95d] Erdős, P. *On some problems in combinatorial set theory.*
  Publ. Inst. Math. 57(71) (1995), 61–65.
- [Sh88] Shelah, S. *Was Sierpiński right? I.* Israel J. Math. 62 (1988), 355–380.
- [Sh26] Shelah, S. *Consistency of square bracket partition relation.* (2026)
  [arXiv:2601.02923](https://arxiv.org/abs/2601.02923)
- [Va99] Various, *Some of Paul’s favorite problems*, Budapest conference booklet,
  problem 7.81 (1999).
-/

@[expose] public section

open Cardinal Combinatorics
open scoped Cardinal

namespace Erdos474

universe u

/- ### The main problem -/

/--
**Erdős Problem 474** ($100 prize).

Under what set-theoretic assumptions is it true that $2^{\aleph_0} \not\to [\aleph_1]^2_3$,
equivalently, that $\mathbb{R}^2$ can be 3-colored so that every uncountable
$A \subseteq \mathbb{R}$ has $A^2$ containing a pair of each color?

This question is **independent of ZFC**, so neither the statement below nor its negation can be
proved. Erdős proved the negative relation under the continuum hypothesis (see
`erdos_474.variants.erdos_under_ch`). Shelah [Sh88] proved that the positive relation
$2^{\aleph_0} \to [\aleph_1]^2_3$ is consistent, with a very large continuum. Shelah
[Sh26, Theorem 0.1] later obtained $2^{\aleph_0} = \aleph_6$ together with a subset of size
$\aleph_2$ using at most two colours for every $3$-colouring of the pairs from $\aleph_5$, which
also gives the positive relation.

It remains open whether the positive relation is consistent with $\mathfrak{c} = \aleph_2$
[Va99, 7.81]. Consistency is a statement about models of ZFC and is not expressed by the
declarations in this file.
-/
@[category research solved, question, AMS 3]
theorem erdos_474 :
    ¬ cardinalBracketRamsey2 (𝔠) (ℵ_ 1) 3 := by
  sorry

/- ### Known results -/

namespace erdos_474.variants

/--
**Sierpinski–Kurepa (2 colors).** $2^{\aleph_0} \not\to [\aleph_1]^2_2$ holds in ZFC.

There exists a 2-coloring of pairs from the continuum with no uncountable monochromatic
subset. Equivalently, every uncountable subset contains a pair of each colour.
-/
@[category research solved, AMS 3]
theorem sierpinski_kurepa : ¬ cardinalBracketRamsey2 (𝔠) (ℵ_ 1) 2 := by
  sorry

/--
**Erdős under CH.** Assuming the Continuum Hypothesis ($\mathfrak{c} = \aleph_1$),
$2^{\aleph_0} \not\to [\aleph_1]^2_3$.

This is Erdős's original positive contribution; the $100 prize was for deciding the
question without assuming CH.
-/
@[category research solved, AMS 3]
theorem erdos_under_ch (hCH : 𝔠 = ℵ_ 1) :
    ¬ cardinalBracketRamsey2 (𝔠) (ℵ_ 1) 3 := by
  sorry

end erdos_474.variants

/- ### Sanity checks -/

/-- **Monotonicity in the color count.** If the bracket relation holds with $r$ colors,
it holds with any $r' \ge r$ colors: more colors only make missing one easier. -/
@[category test, AMS 3]
theorem cardinalBracketRamsey2_mono_colors {α β : Cardinal.{u}} {r r' : ℕ}
    (hr : 0 < r) (h : cardinalBracketRamsey2 α β r) (hrr' : r ≤ r') :
    cardinalBracketRamsey2 α β r' := by
  intro X hX col
  obtain ⟨Y, hY, c, hc⟩ := h X hX (fun s => ⟨min (col s) (r - 1), by omega⟩)
  refine ⟨Y, hY, Fin.castLE hrr' c, fun s hs hsY heq => hc s hs hsY ?_⟩
  ext
  have := c.isLt
  simp only [heq, Fin.val_castLE]
  omega

/-- **Monotonicity in the subset size.** If the bracket relation holds for target $\beta$,
it holds for any $\beta' \le \beta$: smaller target is easier. -/
@[category test, AMS 3]
theorem cardinalBracketRamsey2_mono_target {α β β' : Cardinal.{u}} {r : ℕ}
    (h : cardinalBracketRamsey2 α β r) (hβ : β' ≤ β) :
    cardinalBracketRamsey2 α β' r := by
  intro X hX col
  obtain ⟨Y, hY, c, hc⟩ := h X hX col
  obtain ⟨Z, hZsub, hZcard⟩ := (Cardinal.le_mk_iff_exists_subset).mp (hY ▸ hβ)
  exact ⟨Z, hZcard, c, fun s hs hsZ => hc s hs (hsZ.trans hZsub)⟩

/-- With one vertex and no colors the relation fails: there are no pairs to color, and no color
to omit. -/
@[category test, AMS 3]
theorem not_cardinalBracketRamsey2_one_zero (β : Cardinal.{u}) :
    ¬ cardinalBracketRamsey2 1 β 0 := by
  intro h
  obtain ⟨_, _, c, _⟩ := h PUnit (by simp) fun s => by
    have := s.2 ▸ s.1.card_le_univ
    simp at this
  exact c.elim0

end Erdos474
