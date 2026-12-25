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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Mulmuley–Vazirani–Vazirani Isolation Lemma

This file formalizes the Isolation Lemma of Mulmuley, Vazirani, and Vazirani (1987):
for any nonempty set family `ℱ` on a finite ground set `α` and a uniform random weight
assignment `w : α → Fin N`, the probability that `ℱ` has a *unique* minimum-weight set is
at least `1 - |α| / N`.

The proof works completely in natural-number cardinality without measure theory or
natural-number subtraction, via an explicit `Function.update` injection showing that for
each ground element `x : α`, at most `N^(|α| - 1)` weight assignments can have two
minimum-weight sets disagreeing on `x`.

*References:*
- Ketan Mulmuley, Umesh V. Vazirani, and Vijay V. Vazirani. *Matching is as easy as matrix
  inversion*. Combinatorica, 7(1):105–113, 1987 (STOC 1987).
- Sanjeev Arora and Boaz Barak. *Computational Complexity: A Modern Approach*.
  Cambridge University Press, 2009.
-/

@[expose] public section

namespace ComplexityTheory

section Isolation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Total weight of a subset `S : Finset α` under weight assignment `w : α → Fin N`. -/
def subsetWeight {N : ℕ} (w : α → Fin N) (S : Finset α) : ℕ :=
  ∑ x ∈ S, (w x).val

/-- The subcollection of sets in `ℱ` attaining the minimum weight under `w`. -/
def minWeightSets {N : ℕ} (ℱ : Finset (Finset α)) (w : α → Fin N) : Finset (Finset α) :=
  ℱ.filter fun S => ∀ T ∈ ℱ, subsetWeight w S ≤ subsetWeight w T

/-- `ℱ` has a unique minimum-weight set under `w`. -/
def HasUniqueMinWeight {N : ℕ} (ℱ : Finset (Finset α)) (w : α → Fin N) : Prop :=
  (minWeightSets ℱ w).card = 1

instance instDecidableHasUniqueMinWeight {N : ℕ} (ℱ : Finset (Finset α)) (w : α → Fin N) :
    Decidable (HasUniqueMinWeight ℱ w) :=
  inferInstanceAs (Decidable ((minWeightSets ℱ w).card = 1))

/-- A weight assignment `w` is *bad at `x`* if `ℱ` has two minimum-weight sets under `w`,
one containing `x` and one omitting `x`. -/
def IsBadAt {N : ℕ} (ℱ : Finset (Finset α)) (x : α) (w : α → Fin N) : Prop :=
  (∃ S ∈ minWeightSets ℱ w, x ∈ S) ∧ (∃ T ∈ minWeightSets ℱ w, x ∉ T)

instance instDecidableIsBadAt {N : ℕ} (ℱ : Finset (Finset α)) (x : α) (w : α → Fin N) :
    Decidable (IsBadAt ℱ x w) :=
  inferInstanceAs (Decidable ((∃ S ∈ minWeightSets ℱ w, x ∈ S) ∧
    (∃ T ∈ minWeightSets ℱ w, x ∉ T)))

/-- The finset of weight assignments `w : α → Fin N` that are bad at `x`. -/
def badWeightsAt (ℱ : Finset (Finset α)) (N : ℕ) (x : α) : Finset (α → Fin N) :=
  Finset.univ.filter (IsBadAt ℱ x)

omit [Fintype α] [DecidableEq α] in
private lemma minWeightSets_nonempty {N : ℕ} {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty)
    (w : α → Fin N) : (minWeightSets ℱ w).Nonempty := by
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image ℱ (subsetWeight w) hℱ
  exact ⟨S, by simpa [minWeightSets, hS] using hmin⟩

omit [Fintype α] [DecidableEq α] in
private lemma subsetWeight_eq_of_agree_off {N : ℕ} {w₁ w₂ : α → Fin N} {x : α}
    (h : ∀ y, y ≠ x → w₁ y = w₂ y) {S : Finset α} (hx : x ∉ S) :
    subsetWeight w₁ S = subsetWeight w₂ S := by
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyx : y ≠ x := fun hEq => hx (hEq ▸ hy)
  rw [h y hyx]

omit [Fintype α] in
private lemma subsetWeight_add_val_of_agree_off {N : ℕ} {w₁ w₂ : α → Fin N} {x : α}
    (h : ∀ y, y ≠ x → w₁ y = w₂ y) {S : Finset α} (hx : x ∈ S) :
    subsetWeight w₁ S + (w₂ x).val = (w₁ x).val + subsetWeight w₂ S := by
  have h1 : subsetWeight w₁ S = (w₁ x).val + ∑ y ∈ S.erase x, (w₁ y).val :=
    (Finset.add_sum_erase S (fun y => (w₁ y).val) hx).symm
  have h2 : subsetWeight w₂ S = (w₂ x).val + ∑ y ∈ S.erase x, (w₂ y).val :=
    (Finset.add_sum_erase S (fun y => (w₂ y).val) hx).symm
  have herase : ∑ y ∈ S.erase x, (w₁ y).val = ∑ y ∈ S.erase x, (w₂ y).val := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [h y (Finset.ne_of_mem_erase hy)]
  omega

omit [Fintype α] in
/-- Key uniqueness lemma: fixing all weights outside `x`, at most one weight for `x`
can make `w` bad at `x`. -/
private lemma eq_at_of_isBadAt_of_agree_off {N : ℕ} {ℱ : Finset (Finset α)} {x : α}
    {w₁ w₂ : α → Fin N} (h₁ : IsBadAt ℱ x w₁) (h₂ : IsBadAt ℱ x w₂)
    (hoff : ∀ y, y ≠ x → w₁ y = w₂ y) : w₁ x = w₂ x := by
  obtain ⟨⟨S₁, hS₁m, hxS₁⟩, ⟨T₁, hT₁m, hxT₁⟩⟩ := h₁
  obtain ⟨⟨S₂, hS₂m, hxS₂⟩, ⟨T₂, hT₂m, hxT₂⟩⟩ := h₂
  simp only [minWeightSets, Finset.mem_filter] at hS₁m hT₁m hS₂m hT₂m
  have hT₁_le : subsetWeight w₁ T₁ ≤ subsetWeight w₂ T₂ := by
    calc subsetWeight w₁ T₁ ≤ subsetWeight w₁ T₂ := hT₁m.2 T₂ hT₂m.1
      _ = subsetWeight w₂ T₂ := subsetWeight_eq_of_agree_off hoff hxT₂
  have hT₂_le : subsetWeight w₂ T₂ ≤ subsetWeight w₁ T₁ := by
    calc subsetWeight w₂ T₂ ≤ subsetWeight w₂ T₁ := hT₂m.2 T₁ hT₁m.1
      _ = subsetWeight w₁ T₁ :=
          subsetWeight_eq_of_agree_off (fun y hy => (hoff y hy).symm) hxT₁
  have hS₁_eq_T₁ : subsetWeight w₁ S₁ = subsetWeight w₁ T₁ :=
    le_antisymm (hS₁m.2 T₁ hT₁m.1) (hT₁m.2 S₁ hS₁m.1)
  have hS₂_eq_T₂ : subsetWeight w₂ S₂ = subsetWeight w₂ T₂ :=
    le_antisymm (hS₂m.2 T₂ hT₂m.1) (hT₂m.2 S₂ hS₂m.1)
  have hS_eq : subsetWeight w₁ S₁ = subsetWeight w₂ S₂ := by omega
  have hle1 : subsetWeight w₁ S₁ ≤ subsetWeight w₁ S₂ := hS₁m.2 S₂ hS₂m.1
  have hle2 : subsetWeight w₂ S₂ ≤ subsetWeight w₂ S₁ := hS₂m.2 S₁ hS₁m.1
  have hshift1 := subsetWeight_add_val_of_agree_off hoff hxS₂
  have hshift2 := subsetWeight_add_val_of_agree_off (fun y hy => (hoff y hy).symm) hxS₁
  exact Fin.ext (by omega)

/-- For each element `x : α`, the map `(w, c) ↦ Function.update w x c` injects
`badWeightsAt ℱ N x × Fin N` into all weight assignments `α → Fin N`. -/
lemma badWeightsAt_card_mul_le (ℱ : Finset (Finset α)) (N : ℕ) (x : α) :
    (badWeightsAt ℱ N x).card * N ≤ N ^ Fintype.card α := by
  let Φ : {w // w ∈ badWeightsAt ℱ N x} × Fin N → (α → Fin N) :=
    fun p => Function.update p.1.1 x p.2
  have hΦ : Function.Injective Φ := by
    rintro ⟨⟨w₁, hw₁⟩, c₁⟩ ⟨⟨w₂, hw₂⟩, c₂⟩ hEq
    have hc : c₁ = c₂ := by
      have hx := congrFun hEq x
      simpa [Φ] using hx
    have hoff : ∀ y, y ≠ x → w₁ y = w₂ y := by
      intro y hy
      have hyEq := congrFun hEq y
      simpa [Φ, hy] using hyEq
    rw [badWeightsAt, Finset.mem_filter] at hw₁ hw₂
    have hwx : w₁ x = w₂ x := eq_at_of_isBadAt_of_agree_off hw₁.2 hw₂.2 hoff
    have hw : w₁ = w₂ := funext fun y => by
      by_cases hy : y = x
      · subst hy; exact hwx
      · exact hoff y hy
    cases hw; cases hc; rfl
  have hcard := Fintype.card_le_of_injective Φ hΦ
  simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hcard

/-- Every non-isolating weight assignment for a nonempty family `ℱ` is bad at some `x : α`. -/
private lemma exists_isBadAt_of_not_hasUniqueMinWeight {N : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.Nonempty) {w : α → Fin N} (hbad : ¬ HasUniqueMinWeight ℱ w) :
    ∃ x : α, IsBadAt ℱ x w := by
  have hne : (minWeightSets ℱ w).Nonempty := minWeightSets_nonempty hℱ w
  have hgt : 1 < (minWeightSets ℱ w).card := by
    have hpos : 0 < (minWeightSets ℱ w).card := Finset.card_pos.mpr hne
    have hne1 : (minWeightSets ℱ w).card ≠ 1 := hbad
    omega
  obtain ⟨S, hS, T, hT, hST⟩ := Finset.one_lt_card.mp hgt
  by_contra hall
  push Not at hall
  apply hST
  ext x
  constructor
  · intro hxS
    by_contra hxT
    exact hall x ⟨⟨S, hS, hxS⟩, ⟨T, hT, hxT⟩⟩
  · intro hxT
    by_contra hxS
    exact hall x ⟨⟨T, hT, hxT⟩, ⟨S, hS, hxS⟩⟩

/-- **Mulmuley–Vazirani–Vazirani Isolation Lemma (Bad-Count Form):**
For any nonempty family `ℱ` of subsets of `α` and any `N : ℕ`, the number of weight
assignments `w : α → Fin N` that fail to isolate a unique minimum-weight set satisfies
`#{w | ¬ HasUniqueMinWeight ℱ w} * N ≤ |α| * N^|α|`. -/
theorem mvv_isolation_bad_card_le {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) (N : ℕ) :
    (Finset.univ.filter fun w : α → Fin N => ¬ HasUniqueMinWeight ℱ w).card * N ≤
      Fintype.card α * N ^ Fintype.card α := by
  have hsub :
      (Finset.univ.filter fun w : α → Fin N => ¬ HasUniqueMinWeight ℱ w) ⊆
        Finset.univ.biUnion (badWeightsAt ℱ N) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨x, hx⟩ := exists_isBadAt_of_not_hasUniqueMinWeight hℱ hw.2
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hx⟩⟩
  calc
    (Finset.univ.filter fun w : α → Fin N => ¬ HasUniqueMinWeight ℱ w).card * N
        ≤ (Finset.univ.biUnion (badWeightsAt ℱ N)).card * N :=
          Nat.mul_le_mul_right N (Finset.card_le_card hsub)
    _ ≤ (∑ x : α, (badWeightsAt ℱ N x).card) * N :=
          Nat.mul_le_mul_right N Finset.card_biUnion_le
    _ = ∑ x : α, (badWeightsAt ℱ N x).card * N := Finset.sum_mul _ _ _
    _ ≤ ∑ _x : α, N ^ Fintype.card α :=
          Finset.sum_le_sum fun x _ => badWeightsAt_card_mul_le ℱ N x
    _ = Fintype.card α * N ^ Fintype.card α := by simp

/-- **MVV Isolation Lemma (Good-Count Form, Subtraction-Free):**
For any nonempty family `ℱ` on `α`,
`N^|α| * N ≤ #{w | HasUniqueMinWeight ℱ w} * N + |α| * N^|α|`. -/
theorem mvv_isolation_good_card_ge {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) (N : ℕ) :
    N ^ Fintype.card α * N ≤
      (Finset.univ.filter fun w : α → Fin N => HasUniqueMinWeight ℱ w).card * N +
        Fintype.card α * N ^ Fintype.card α := by
  have hpart :
      (Finset.univ.filter fun w : α → Fin N => HasUniqueMinWeight ℱ w).card +
        (Finset.univ.filter fun w : α → Fin N => ¬ HasUniqueMinWeight ℱ w).card =
        N ^ Fintype.card α := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  have hbad := mvv_isolation_bad_card_le hℱ N
  have hmul :
      (Finset.univ.filter fun w : α → Fin N => HasUniqueMinWeight ℱ w).card * N +
        (Finset.univ.filter fun w : α → Fin N => ¬ HasUniqueMinWeight ℱ w).card * N =
        N ^ Fintype.card α * N := by
    rw [← Nat.add_mul, hpart]
  omega

/-- **MVV Isolation Lemma (At Least Half Isolate):**
When `0 < N` and `2 * |α| ≤ N`, at least half of all weight assignments `w : α → Fin N`
isolate a unique minimum-weight set in `ℱ`. -/
theorem mvv_isolation_half {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) {N : ℕ}
    (hN_pos : 0 < N) (hN : 2 * Fintype.card α ≤ N) :
    N ^ Fintype.card α ≤
      2 * (Finset.univ.filter fun w : α → Fin N => HasUniqueMinWeight ℱ w).card := by
  have hgood := mvv_isolation_good_card_ge hℱ N
  have h1 : 2 * Fintype.card α * N ^ Fintype.card α ≤ N * N ^ Fintype.card α :=
    Nat.mul_le_mul_right _ hN
  have h2 : N ^ Fintype.card α * N ≤
      2 * (Finset.univ.filter fun w : α → Fin N => HasUniqueMinWeight ℱ w).card * N := by
    have hmul : 2 * (N ^ Fintype.card α * N) ≤
        2 * (Finset.univ.filter fun w : α → Fin N => HasUniqueMinWeight ℱ w).card * N +
          2 * Fintype.card α * N ^ Fintype.card α := by
      linarith
    have hcomm : N * N ^ Fintype.card α = N ^ Fintype.card α * N := Nat.mul_comm _ _
    linarith
  exact Nat.le_of_mul_le_mul_right h2 hN_pos

/-- **Existence of an Isolating Weight Assignment:**
Whenever `|α| < N`, every nonempty family `ℱ` on `α` admits a weight assignment
`w : α → Fin N` with a unique minimum-weight set. -/
theorem exists_isolating_weight {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) {N : ℕ}
    (hN : Fintype.card α < N) :
    ∃ w : α → Fin N, HasUniqueMinWeight ℱ w := by
  have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
  have hpow_pos : 0 < N ^ Fintype.card α := Nat.pow_pos hN_pos
  have hgood := mvv_isolation_good_card_ge hℱ N
  have hlt : Fintype.card α * N ^ Fintype.card α < N ^ Fintype.card α * N := by
    rw [Nat.mul_comm (N ^ Fintype.card α) N]
    exact Nat.mul_lt_mul_of_pos_right hN hpow_pos
  have hpos :
      0 < (Finset.univ.filter fun w : α → Fin N => HasUniqueMinWeight ℱ w).card := by
    by_contra h0
    have hz : (Finset.univ.filter fun w : α → Fin N => HasUniqueMinWeight ℱ w).card = 0 := by
      omega
    rw [hz, zero_mul, zero_add] at hgood
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨w, (Finset.mem_filter.mp hw).2⟩

/-- **MVV Isolation Lemma (Rational Probability Form):**
For `0 < N`, the fraction of isolating weight assignments is at least `1 - |α| / N`. -/
theorem mvv_isolation_rat {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) {N : ℕ} (hN : 0 < N) :
    1 - (Fintype.card α : ℚ) / (N : ℚ) ≤
      ((Finset.univ.filter fun w : α → Fin N => HasUniqueMinWeight ℱ w).card : ℚ) /
        ((N ^ Fintype.card α : ℕ) : ℚ) := by
  have hgood : ((N ^ Fintype.card α * N : ℕ) : ℚ) ≤
      (((Finset.univ.filter fun w : α → Fin N => HasUniqueMinWeight ℱ w).card * N +
        Fintype.card α * N ^ Fintype.card α : ℕ) : ℚ) :=
    Nat.cast_le.mpr (mvv_isolation_good_card_ge hℱ N)
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hPq : (0 : ℚ) < ((N ^ Fintype.card α : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.pow_pos hN)
  have hdenom : (0 : ℚ) < ((N ^ Fintype.card α : ℕ) : ℚ) * (N : ℚ) := mul_pos hPq hNq
  rw [sub_le_iff_le_add]
  have hdiv :
      (1 : ℚ) ≤
        ((Finset.univ.filter fun w : α → Fin N => HasUniqueMinWeight ℱ w).card : ℚ) /
          ((N ^ Fintype.card α : ℕ) : ℚ) + (Fintype.card α : ℚ) / (N : ℚ) := by
    rw [div_add_div _ _ (ne_of_gt hPq) (ne_of_gt hNq), le_div_iff₀ hdenom, one_mul]
    push_cast at hgood ⊢
    linarith
  exact hdiv

end Isolation

end ComplexityTheory
