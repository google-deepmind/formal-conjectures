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
# Open problems on permutation patterns: unimodality and moment sequences

A permutation $\tau$ of length `k` is contained in a permutation $\pi$ of length `n` if $\pi$ has a
subsequence that is order-isomorphic to $\tau$. The permutations contained in $\pi$ form a ranked
poset, graded by length. Conjecture 2.1 asks whether the rank sizes of every principal downset
are unimodal. Conjecture 2.2 (McNamara and Steingrímsson) asks the same for every interval.
Question 2.7 (Elvey Price) asks whether the number of permutations of length `n` that avoid a
fixed pattern is always a Stieltjes moment sequence.

*Reference:* [arxiv/2602.16355](https://arxiv.org/abs/2602.16355)
**An assortment of problems in permutation patterns: unimodality, equivalence, derangements, and
sorting**
by *Vincent Vatter*
-/

@[expose] public section

open MeasureTheory

namespace Arxiv.«2602.16355»

/-- The permutation $\tau$ of length `k` is contained in the permutation `p` of length `n`: there is
a strictly increasing choice of positions of `p` that is order-isomorphic to $\tau$. -/
def IsPattern {k n : ℕ} (τ : Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i j, τ i < τ j ↔ p (f i) < p (f j)

/-- A sequence `a` is unimodal on `[lo, hi]`: it weakly increases up to some `m` in the range and
weakly decreases afterwards. -/
def IsUnimodalOn (a : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∃ m ∈ Set.Icc lo hi,
    (∀ i ∈ Set.Icc lo m, ∀ j ∈ Set.Icc lo m, i ≤ j → a i ≤ a j) ∧
    (∀ i ∈ Set.Icc m hi, ∀ j ∈ Set.Icc m hi, i ≤ j → a j ≤ a i)

/-- **Conjecture 2.1**: every principal downset in the permutation pattern poset is
rank-unimodal. The rank sizes of the downset of `p` are the numbers of permutations of each
length `k` that are contained in `p`. -/
@[category research open, AMS 5]
theorem principal_downset_unimodal (n : ℕ) (p : Equiv.Perm (Fin n)) :
    IsUnimodalOn (fun k => {τ : Equiv.Perm (Fin k) | IsPattern τ p}.ncard) 0 n := by
  sorry

/-- **Conjecture 2.2** (McNamara and Steingrímsson): every interval in the permutation pattern
poset is rank-unimodal. For $\sigma$ contained in `p`, the rank sizes of the interval $[\sigma, p]$
are the numbers of permutations $\tau$ of each length `k` with $\sigma$ contained in $\tau$ and
$\tau$ contained in `p`. -/
@[category research open, AMS 5]
theorem interval_unimodal {s n : ℕ} (σ : Equiv.Perm (Fin s)) (p : Equiv.Perm (Fin n))
    (h : IsPattern σ p) :
    IsUnimodalOn
      (fun k => {τ : Equiv.Perm (Fin k) | IsPattern σ τ ∧ IsPattern τ p}.ncard) s n := by
  sorry

/-- **Question 2.7** (Elvey Price): is the number of permutations of length `n` that avoid $\beta$ a
Stieltjes moment sequence for every $\beta$ of length at least two? That is, is there a measure on
$[0, \infty)$ whose `n`-th moment is the number of avoiders of length `n`, for every `n`? -/
@[category research open, question, AMS 5]
theorem avoiders_stieltjes_moment_sequence :
    ∀ (k : ℕ) (β : Equiv.Perm (Fin k)), 2 ≤ k →
      ∃ μ : Measure ℝ, μ (Set.Iio 0) = 0 ∧ ∀ n : ℕ,
        ((({p : Equiv.Perm (Fin n) | ¬ IsPattern β p}.ncard : ℕ) : ENNReal)) =
          ∫⁻ x, ENNReal.ofReal x ^ n ∂μ := by
  sorry

end Arxiv.«2602.16355»
