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
# Erdős Problem 265

*References:*
- [erdosproblems.com/265](https://www.erdosproblems.com/265)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial
  number theory*. Monographies de L'Enseignement Mathematique (1980).
- [Er88c] Erdős, P., *On the irrationality of certain series: problems and results*.
  New advances in transcendence theory (Durham, 1986) (1988), 102–109.
- [KoTa24] Kovač, V. and Tao, T., *On several irrationality problems for Ahmes series*.
  [arXiv:2406.17593](https://arxiv.org/abs/2406.17593) (2024).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos265

/-- A strictly increasing sequence of positive integers for which both reciprocal series
converge to rational numbers. If the sequence begins with $1$, that term is retained in the
first series and omitted from the second, where its denominator would be zero.
Deleting this finite prefix changes the first sum by a rational number. -/
def IsRationalPairSequence (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ 1 ≤ a 0 ∧
    (∃ q : ℚ, HasSum (fun n ↦ (1 : ℝ) / a n) (q : ℝ)) ∧
    (∃ q : ℚ, HasSum (fun n : {n : ℕ // a n ≠ 1} ↦
      (1 : ℝ) / ((a n : ℝ) - 1)) (q : ℝ))

def erdos_265.answer : Set (ℕ → ℕ) := sorry

/--
Let $1 \leq a_1 < a_2 < \cdots$ be an increasing sequence of integers. How fast can
$a_n \to \infty$ grow if $\sum \frac{1}{a_n}$ and $\sum \frac{1}{a_n - 1}$ are both rational?

Determine which functions $f$ can be eventual lower bounds for such a sequence.
This records all attainable growth bounds without assuming that a fastest sequence exists.
-/
@[category research open, question value, AMS 11]
theorem erdos_265 :
    ∀ f : ℕ → ℕ, f ∈ erdos_265.answer ↔
      ∃ a : ℕ → ℕ, IsRationalPairSequence a ∧ ∀ᶠ n in atTop, f n ≤ a n := by
  sorry

/-- Cantor observed that $a_n = \binom{n}{2}$ is such a sequence.
The first series starts at $n=2$; the second starts at $n=3$ to omit the undefined term. -/
@[category test, AMS 11]
theorem cantor_example :
    (∃ q : ℚ, HasSum (fun n : Set.Ici (2 : ℕ) ↦
      (1 : ℝ) / (n.val.choose 2 : ℝ)) (q : ℝ)) ∧
    (∃ q : ℚ, HasSum (fun n : Set.Ici (3 : ℕ) ↦
      (1 : ℝ) / ((n.val.choose 2 : ℝ) - 1)) (q : ℝ)) := by
  -- Telescoping: the partial sums of `1/(n+k+1) - 1/(n+k+2)` collapse to `1/(k+1) - 1/(n+k+1)`.
  have key : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ (1 : ℝ) / (n + k + 1) - 1 / (n + k + 2)) (1 / (k + 1)) := by
    intro k
    have hnonneg : ∀ i : ℕ, (0 : ℝ) ≤ 1 / (i + k + 1) - 1 / (i + k + 2) := fun i ↦ by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
    have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((1 : ℝ) / (i + k + 1) - 1 / (i + k + 2)) =
        1 / (k + 1) - 1 / (n + k + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp only [hsum]
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + k + 1)) atTop (𝓝 0) := by
      simp only [one_div]
      exact Tendsto.inv_tendsto_atTop (tendsto_atTop_add_const_right _ 1
        (tendsto_atTop_add_const_right _ (k : ℝ) tendsto_natCast_atTop_atTop))
    simpa using tendsto_const_nhds.sub h1
  -- Reindex a sum over `ℕ` to a sum over the subtype `Set.Ici k`.
  have reindex : ∀ (k : ℕ) (f : ℕ → ℝ) (c : ℝ), HasSum (fun n : ℕ ↦ f (n + k)) c →
      HasSum (fun m : Set.Ici k ↦ f m.1) c := by
    intro k f c h
    refine (Equiv.hasSum_iff (⟨fun n ↦ ⟨n + k, by simp⟩, fun m ↦ m.1 - k, fun n ↦ by simp,
      fun m ↦ Subtype.ext (Nat.sub_add_cancel m.2)⟩ : ℕ ≃ Set.Ici k)).mp ?_
    simpa [Function.comp_def] using h
  refine ⟨⟨2, ?_⟩, ⟨11 / 9, ?_⟩⟩
  · -- `1/C(n+2,2) = 2 (1/(n+1) - 1/(n+2))`, one telescope.
    refine reindex 2 (fun x ↦ (1 : ℝ) / (x.choose 2 : ℝ)) _ ?_
    convert (key 0).mul_left 2 using 1
    · funext n
      rw [Nat.cast_choose_two]
      push_cast
      rw [show ((n : ℝ) + 2) - 1 = (n : ℝ) + 1 by ring]
      field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0), (by positivity : ((n : ℝ) + 2) ≠ 0)]
      ring
    · norm_num
  · -- `1/(C(n+3,2) - 1) = (2/3)(1/(n+1) - 1/(n+4))`, three chained telescopes.
    refine reindex 3 (fun x ↦ (1 : ℝ) / ((x.choose 2 : ℝ) - 1)) _ ?_
    convert (((key 0).add (key 1)).add (key 2)).mul_left (2 / 3 : ℝ) using 1
    · funext n
      rw [Nat.cast_choose_two]
      push_cast
      rw [show ((n : ℝ) + 3) * ((n : ℝ) + 3 - 1) / 2 - 1 = ((n : ℝ) + 1) * ((n : ℝ) + 4) / 2
        by ring]
      field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0), (by positivity : ((n : ℝ) + 2) ≠ 0),
        (by positivity : ((n : ℝ) + 3) ≠ 0), (by positivity : ((n : ℝ) + 4) ≠ 0)]
      ring
    · norm_num

/-- It remains open whether one can achieve $\limsup a_n^{1/2^n}>1$.
The infinitely-often formulation also covers an infinite limsup. -/
@[category research open, question, AMS 11]
theorem erdos_265.variants.limsup_gt_one :
    ∃ a : ℕ → ℕ, IsRationalPairSequence a ∧
      ∃ c : ℝ, 1 < c ∧ ∃ᶠ n in atTop, c ^ (2 ^ n) ≤ (a n : ℝ) := by
  sorry

/-- Erdős believed $a_n^{1/n}\to\infty$ to be possible.
This follows from the doubly exponential construction of Kovač and Tao [KoTa24]. -/
@[category research solved, AMS 11]
theorem erdos_265.variants.super_exponential :
    ∃ a : ℕ → ℕ, IsRationalPairSequence a ∧
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop atTop := by
  sorry

/-- Kovač and Tao [KoTa24] proved that such a sequence can grow doubly exponentially:
$a_n^{1/\beta^n}\to\infty$ for some $\beta>1$. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000012"]
theorem erdos_265.variants.kovac_tao :
    ∃ β : ℝ, 1 < β ∧ ∃ a : ℕ → ℕ, IsRationalPairSequence a ∧
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (β ^ n))) atTop atTop := by
  sorry

/-- A folklore result states that $\sum 1/a_n$ is irrational whenever
$a_n^{1/2^n}\to\infty$.

A standalone pure-Mathlib Lean 4 proof (zero external hypotheses) is verified in
`https://github.com/Magicalliuning/erdos-265-folklore-irrational-lean` (commit `106f6a6`). -/
@[category research solved, AMS 11]
theorem erdos_265.variants.folklore_irrational (a : ℕ → ℕ) (ha : StrictMono a)
    (h₀ : 1 ≤ a 0)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    Irrational (∑' n, (1 : ℝ) / (a n : ℝ)) := by
  sorry

/-- Such a sequence cannot satisfy $a_n^{1/2^n}\to\infty$, by the folklore irrationality
criterion.

A standalone pure-Mathlib Lean 4 proof (zero external hypotheses) is verified in
`https://github.com/Magicalliuning/erdos-265-folklore-irrational-lean` (commit `106f6a6`). -/
@[category research solved, AMS 11]
theorem erdos_265.variants.folklore_upper_bound (a : ℕ → ℕ)
    (hg : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (2 ^ n : ℝ))) atTop atTop) :
    ¬ IsRationalPairSequence a := by
  sorry

end Erdos265
