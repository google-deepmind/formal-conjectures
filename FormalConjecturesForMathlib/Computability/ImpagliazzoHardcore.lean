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

public import FormalConjecturesForMathlib.Computability.BPPSubsetInPPoly
public import FormalConjecturesForMathlib.Computability.Circuit
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Impagliazzo's Hardcore Lemma

A completely discrete, division-free formalization of Impagliazzo's Hardcore Lemma
(Impagliazzo, FOCS 1995, §3) using the piecewise-quadratic integer potential method, together with
its instantiation for straight-line `CircuitGate` Boolean circuits reusing the parallel composition
and `O(k²)` threshold circuits from `BPPSubsetInPPoly.lean`.

## Main results

* `ComplexityTheory.impagliazzo_hardcore_measure`: If no majority of at most `k²` predictors from a
  class `𝒞` errs on fewer than a `δ = d₁ / d₂` fraction of inputs in a finite domain `α`, then
  there exists a `δ`-dense measure `M(x) = w(x) / k` (`0 ≤ w x ≤ k`) on which every `h ∈ 𝒞` has
  signed advantage at most `ε = e₁ / e₂` (equivalently, weighted accuracy at most `1/2 + ε`).
* `ComplexityTheory.impagliazzo_hardcore_circuit`: Instantiation for straight-line `CircuitGate`
  Boolean circuits: if no circuit of size `≤ k² * s' + k⁴ + 2 * k² + 2` computes `f` on more than
  a `1 - δ` fraction of `{0, 1}ⁿ`, then `f` admits a `δ`-dense hardcore measure on which no circuit
  of size `≤ s'` achieves advantage greater than `ε`.
* `ComplexityTheory.impagliazzo_hardcore_circuit_accuracy`: Weighted-accuracy formulation
  (`2 * e₂ * ∑_{C(x) = f(x)} w(x) ≤ (e₂ + 2 * e₁) * ∑_x w(x)` with `0 < ∑_x w(x)`).
-/

@[expose] public section

namespace ComplexityTheory

section IntegerPotential

/-- Scaled measure weight `m_k(a) = max 0 (min k (k - a)) ∈ {0, ..., k}`, representing the
hardcore measure value `M(x) = m_k(a(x)) / k ∈ [0, 1]`. -/
def hcWeight (k : ℕ) (a : ℤ) : ℤ :=
  max 0 (min (k : ℤ) ((k : ℤ) - a))

/-- Piecewise-quadratic integer potential `P_k(a)` driving Impagliazzo's smooth boosting proof. -/
def hcPot (k : ℕ) (a : ℤ) : ℤ :=
  if a ≤ 0 then 2 * (k : ℤ) * a
  else if a < (k : ℤ) then 2 * (k : ℤ) * a - a ^ 2
  else (k : ℤ) ^ 2

/-- Signed agreement indicator: `+1` when `b₁ = b₂`, and `-1` otherwise. -/
def agreeSign (b₁ b₂ : Bool) : ℤ :=
  if b₁ = b₂ then 1 else -1

/-- Strict-threshold majority vote of `t` Boolean predictors (`t / 2 + 1` true votes required).
Works uniformly for both even and odd `t` (including `t = 0`). -/
def majOfPreds {α : Type*} {t : ℕ} (cs : Fin t → α → Bool) (x : α) : Bool :=
  decide (t / 2 + 1 ≤ (Finset.univ.filter fun j : Fin t => cs j x = true).card)

lemma hcWeight_nonneg (k : ℕ) (a : ℤ) : 0 ≤ hcWeight k a := by
  unfold hcWeight
  exact le_max_left 0 _

lemma hcWeight_le (k : ℕ) (a : ℤ) : hcWeight k a ≤ k := by
  unfold hcWeight
  exact max_le (Int.natCast_nonneg k) (min_le_left _ _)

lemma hcWeight_of_nonpos (k : ℕ) {a : ℤ} (ha : a ≤ 0) : hcWeight k a = k := by
  unfold hcWeight
  have h1 : min (k : ℤ) ((k : ℤ) - a) = (k : ℤ) := min_eq_left (by omega)
  rw [h1]
  exact max_eq_right (Int.natCast_nonneg k)

lemma hcPot_zero (k : ℕ) : hcPot k 0 = 0 := by
  simp [hcPot]

lemma hcPot_le_sq (k : ℕ) (a : ℤ) : hcPot k a ≤ (k : ℤ) ^ 2 := by
  unfold hcPot
  split_ifs with h1 h2
  · have hka : 2 * (k : ℤ) * a ≤ 0 := by nlinarith
    have hsq : (0 : ℤ) ≤ (k : ℤ) ^ 2 := sq_nonneg _
    linarith
  · nlinarith [sq_nonneg ((k : ℤ) - a)]
  · exact le_rfl

/-- Key one-step potential inequality: for any score `a : ℤ` and signed step `σ ∈ {-1, +1}`,
`hcPot k (a + σ) - hcPot k a ≥ 2 * hcWeight k a * σ - 1`. -/
lemma hcPot_step (k : ℕ) (a : ℤ) (b₁ b₂ : Bool) :
    2 * hcWeight k a * agreeSign b₁ b₂ - 1 ≤ hcPot k (a + agreeSign b₁ b₂) - hcPot k a := by
  have hw : hcWeight k a =
      if a ≤ 0 then (k : ℤ) else if a < (k : ℤ) then (k : ℤ) - a else 0 := by
    unfold hcWeight
    split_ifs <;> omega
  rw [hw]
  unfold agreeSign hcPot
  split_ifs <;> nlinarith

/-- Whenever the majority predictor `majOfPreds cs` errs at `x`, the cumulative signed score
`∑ j, agreeSign (cs j x) (f x)` is nonpositive. -/
lemma score_nonpos_of_majOfPreds_ne {α : Type*} {t : ℕ} (cs : Fin t → α → Bool)
    (f : α → Bool) (x : α) (herr : majOfPreds cs x ≠ f x) :
    ∑ j : Fin t, agreeSign (cs j x) (f x) ≤ 0 := by
  let T := (Finset.univ.filter fun j : Fin t => cs j x = true).card
  let F := (Finset.univ.filter fun j : Fin t => cs j x = false).card
  have hTF : T + F = t := by
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin t => cs j x = true)
        (Finset.univ.filter fun j : Fin t => cs j x = false) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      simp [h1] at h2
    have hunion :
        (Finset.univ.filter fun j : Fin t => cs j x = true) ∪
          (Finset.univ.filter fun j : Fin t => cs j x = false) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases cs j x <;> simp
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  have hsplit : ∀ b : Bool,
      ∑ j : Fin t, agreeSign (cs j x) b =
        ((Finset.univ.filter fun j : Fin t => cs j x = b).card : ℤ) -
          ((Finset.univ.filter fun j : Fin t => cs j x ≠ b).card : ℤ) := by
    intro b
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin t => cs j x = b)]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin t => cs j x = b),
        agreeSign (cs j x) b =
        ((Finset.univ.filter fun j : Fin t => cs j x = b).card : ℤ) := by
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin t => cs j x = b), agreeSign (cs j x) b
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin t => cs j x = b), (1 : ℤ) := by
              apply Finset.sum_congr rfl
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              simp [agreeSign, hj]
        _ = ((Finset.univ.filter fun j : Fin t => cs j x = b).card : ℤ) := by simp
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin t => ¬cs j x = b),
        agreeSign (cs j x) b =
        -((Finset.univ.filter fun j : Fin t => cs j x ≠ b).card : ℤ) := by
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin t => ¬cs j x = b), agreeSign (cs j x) b
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin t => ¬cs j x = b), (-1 : ℤ) := by
              apply Finset.sum_congr rfl
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              simp [agreeSign, hj]
        _ = -((Finset.univ.filter fun j : Fin t => cs j x ≠ b).card : ℤ) := by simp
    rw [h1, h2]
    ring
  cases hf : f x
  · -- `f x = false`, so `majOfPreds cs x = true`, hence `t / 2 + 1 ≤ T`
    rw [hf] at herr
    have hmaj : t / 2 + 1 ≤ T := by
      unfold majOfPreds at herr
      simpa using herr
    rw [hsplit false]
    have hne : (Finset.univ.filter fun j : Fin t => cs j x ≠ false) =
        (Finset.univ.filter fun j : Fin t => cs j x = true) := by
      ext j; simp
    rw [hne]
    change (F : ℤ) - (T : ℤ) ≤ 0
    omega
  · -- `f x = true`, so `majOfPreds cs x = false`, hence `T < t / 2 + 1`
    rw [hf] at herr
    have hmaj : ¬(t / 2 + 1 ≤ T) := by
      unfold majOfPreds at herr
      simpa using herr
    rw [hsplit true]
    have hne : (Finset.univ.filter fun j : Fin t => cs j x ≠ true) =
        (Finset.univ.filter fun j : Fin t => cs j x = false) := by
      ext j; simp
    rw [hne]
    change (T : ℤ) - (F : ℤ) ≤ 0
    omega

/-- Every error of `majOfPreds cs` carries full weight `k` in the induced hardcore measure. -/
lemma card_majOfPreds_ne_mul_le_sum_hcWeight {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} (k : ℕ) (cs : Fin t → α → Bool) (f : α → Bool) :
    (k : ℤ) * ((Finset.univ.filter fun x : α => majOfPreds cs x ≠ f x).card : ℤ) ≤
      ∑ x : α, hcWeight k (∑ j : Fin t, agreeSign (cs j x) (f x)) := by
  let err := Finset.univ.filter fun x : α => majOfPreds cs x ≠ f x
  calc (k : ℤ) * (err.card : ℤ)
      = ∑ _x ∈ err, (k : ℤ) := by simp [mul_comm]
    _ = ∑ x ∈ err, hcWeight k (∑ j : Fin t, agreeSign (cs j x) (f x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [err, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact (hcWeight_of_nonpos k (score_nonpos_of_majOfPreds_ne cs f x hx)).symm
    _ ≤ ∑ x : α, hcWeight k (∑ j : Fin t, agreeSign (cs j x) (f x)) := by
        apply Finset.sum_le_univ_sum_of_nonneg
        intro x
        exact hcWeight_nonneg k _

end IntegerPotential

section AbstractHardcore

/-- **Impagliazzo's Hardcore Lemma (Abstract Finite Form, Zero-`ℝ`)**:
Let `f : α → Bool` on a nonempty finite domain `α`, let `𝒞` be any class of Boolean predictors,
and let `δ = d₁ / d₂`, `ε = e₁ / e₂`, and `k ≥ 1` satisfy `d₂ * e₂ ≤ 2 * d₁ * e₁ * k`.
If no majority of `t ≤ k²` predictors from `𝒞` errs on fewer than a `δ` fraction of `α`, then
there exists an integer-scaled measure `w : α → ℤ` with `0 ≤ w x ≤ k` and density at least `δ`
(`d₁ * k * |α| ≤ d₂ * ∑ x, w x`) such that every `h ∈ 𝒞` has signed advantage at most `ε` on `w`:
`e₂ * ∑ x, w x * agreeSign (h x) (f x) ≤ 2 * e₁ * ∑ x, w x`. -/
theorem impagliazzo_hardcore_measure
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (f : α → Bool) (𝒞 : Set (α → Bool))
    (d₁ d₂ e₁ e₂ k : ℕ) (hd₂ : 0 < d₂) (he₂ : 0 < e₂) (hk : 0 < k)
    (hstep : d₂ * e₂ ≤ 2 * d₁ * e₁ * k)
    (hhard : ∀ (t : ℕ) (cs : Fin t → α → Bool), t ≤ k ^ 2 → (∀ j, cs j ∈ 𝒞) →
      d₁ * Fintype.card α ≤ d₂ * (Finset.univ.filter fun x => majOfPreds cs x ≠ f x).card) :
    ∃ w : α → ℤ,
      (∀ x, 0 ≤ w x ∧ w x ≤ k) ∧
      (d₁ : ℤ) * (k : ℤ) * (Fintype.card α : ℤ) ≤ (d₂ : ℤ) * ∑ x, w x ∧
      ∀ h ∈ 𝒞, (e₂ : ℤ) * ∑ x, w x * agreeSign (h x) (f x) ≤
        2 * (e₁ : ℤ) * ∑ x, w x := by
  by_contra hno
  push Not at hno
  have hcard_pos : (0 : ℤ) < (Fintype.card α : ℤ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hd₂_pos : (0 : ℤ) < (d₂ : ℤ) := by exact_mod_cast hd₂
  have he₂_pos : (0 : ℤ) < (e₂ : ℤ) := by exact_mod_cast he₂
  have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hd₁_pos : (0 : ℤ) < (d₁ : ℤ) := by
    by_contra h
    have hd1_zero : d₁ = 0 := by omega
    subst hd1_zero
    have : 0 < d₂ * e₂ := Nat.mul_pos hd₂ he₂
    omega
  have he₁_pos : (0 : ℤ) < (e₁ : ℤ) := by
    by_contra h
    have he1_zero : e₁ = 0 := by omega
    subst he1_zero
    have : 0 < d₂ * e₂ := Nat.mul_pos hd₂ he₂
    omega
  have hstep_int : (d₂ : ℤ) * (e₂ : ℤ) ≤ 2 * (d₁ : ℤ) * (e₁ : ℤ) * (k : ℤ) := by
    exact_mod_cast hstep
  -- Build a sequence of `i ≤ k²` predictors whose total potential grows strictly faster than `|α|`
  -- at every round.
  have hrec : ∀ i : ℕ, i ≤ k ^ 2 →
      ∃ cs : Fin i → α → Bool,
        (∀ j, cs j ∈ 𝒞) ∧
        (i : ℤ) * (Fintype.card α : ℤ) + (if i = 0 then 0 else 1) ≤
          ∑ x : α, hcPot k (∑ j : Fin i, agreeSign (cs j x) (f x)) := by
    intro i hi
    induction i with
    | zero =>
        refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩
        simp [hcPot_zero]
    | succ i ih =>
        obtain ⟨cs, hmem, hphi⟩ := ih (by omega)
        let score : α → ℤ := fun x => ∑ j : Fin i, agreeSign (cs j x) (f x)
        let w : α → ℤ := fun x => hcWeight k (score x)
        have hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ k := fun x =>
          ⟨hcWeight_nonneg k (score x), hcWeight_le k (score x)⟩
        have hw_dense : (d₁ : ℤ) * (k : ℤ) * (Fintype.card α : ℤ) ≤ (d₂ : ℤ) * ∑ x, w x := by
          have h1 : (d₁ : ℤ) * (Fintype.card α : ℤ) ≤
              (d₂ : ℤ) * ((Finset.univ.filter fun x => majOfPreds cs x ≠ f x).card : ℤ) := by
            exact_mod_cast hhard i cs (by omega) hmem
          have h2 : (k : ℤ) * ((Finset.univ.filter fun x => majOfPreds cs x ≠ f x).card : ℤ) ≤
              ∑ x, w x := card_majOfPreds_ne_mul_le_sum_hcWeight k cs f
          nlinarith
        obtain ⟨h, hh_mem, hh_adv⟩ := hno w hw_bounds hw_dense
        let S : ℤ := ∑ x : α, w x * agreeSign (h x) (f x)
        have hS_gt : (Fintype.card α : ℤ) < S := by
          have hmul1 : 2 * (d₁ : ℤ) * (e₁ : ℤ) * (k : ℤ) * (Fintype.card α : ℤ) ≤
              2 * (e₁ : ℤ) * ((d₂ : ℤ) * ∑ x, w x) := by nlinarith
          have hmul2 : 2 * (e₁ : ℤ) * ((d₂ : ℤ) * ∑ x, w x) <
              (d₂ : ℤ) * (e₂ : ℤ) * S := by
            have : (d₂ : ℤ) * (2 * (e₁ : ℤ) * ∑ x, w x) < (d₂ : ℤ) * ((e₂ : ℤ) * S) :=
              mul_lt_mul_of_pos_left hh_adv hd₂_pos
            linarith
          have hmul3 : (d₂ : ℤ) * (e₂ : ℤ) * (Fintype.card α : ℤ) ≤
              2 * (d₁ : ℤ) * (e₁ : ℤ) * (k : ℤ) * (Fintype.card α : ℤ) := by nlinarith
          have hde_pos : (0 : ℤ) < (d₂ : ℤ) * (e₂ : ℤ) := mul_pos hd₂_pos he₂_pos
          have hstrict : (d₂ : ℤ) * (e₂ : ℤ) * (Fintype.card α : ℤ) <
              (d₂ : ℤ) * (e₂ : ℤ) * S := lt_of_le_of_lt (le_trans hmul3 hmul1) hmul2
          exact lt_of_mul_lt_mul_left hstrict (le_of_lt hde_pos)
        let cs' : Fin (i + 1) → α → Bool := Fin.snoc cs h
        have hmem' : ∀ j : Fin (i + 1), cs' j ∈ 𝒞 := by
          refine Fin.lastCases ?_ ?_
          · simpa [cs'] using hh_mem
          · intro j; simpa [cs'] using hmem j
        have hscore' : ∀ x : α,
            ∑ j : Fin (i + 1), agreeSign (cs' j x) (f x) = score x + agreeSign (h x) (f x) := by
          intro x
          rw [Fin.sum_univ_castSucc]
          simp [cs', score]
        have hstep_sum :
            2 * S - (Fintype.card α : ℤ) ≤
              (∑ x : α, hcPot k (∑ j : Fin (i + 1), agreeSign (cs' j x) (f x))) -
                (∑ x : α, hcPot k (score x)) := by
          calc 2 * S - (Fintype.card α : ℤ)
              = ∑ x : α, (2 * w x * agreeSign (h x) (f x) - 1) := by
                  simp [S, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
            _ ≤ ∑ x : α, (hcPot k (score x + agreeSign (h x) (f x)) - hcPot k (score x)) := by
                  apply Finset.sum_le_sum
                  intro x _
                  exact hcPot_step k (score x) (h x) (f x)
            _ = (∑ x : α, hcPot k (∑ j : Fin (i + 1), agreeSign (cs' j x) (f x))) -
                  (∑ x : α, hcPot k (score x)) := by
                  rw [Finset.sum_sub_distrib]
                  congr 1
                  apply Finset.sum_congr rfl
                  intro x _
                  rw [hscore' x]
        refine ⟨cs', hmem', ?_⟩
        have hbase : (i : ℤ) * (Fintype.card α : ℤ) ≤ ∑ x : α, hcPot k (score x) := by
          split_ifs at hphi <;> linarith
        have hcast : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [hcast]
        linarith
  obtain ⟨cs, _, hphi⟩ := hrec (k ^ 2) le_rfl
  have hk2_ne : k ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.pos_iff_ne_zero.mp hk)
  rw [if_neg hk2_ne] at hphi
  have hupper :
      ∑ x : α, hcPot k (∑ j : Fin (k ^ 2), agreeSign (cs j x) (f x)) ≤
        ((k ^ 2 : ℕ) : ℤ) * (Fintype.card α : ℤ) := by
    calc ∑ x : α, hcPot k (∑ j : Fin (k ^ 2), agreeSign (cs j x) (f x))
        ≤ ∑ _x : α, (k : ℤ) ^ 2 := Finset.sum_le_sum fun x _ => hcPot_le_sq k _
      _ = (Fintype.card α : ℤ) * (k : ℤ) ^ 2 := by simp
      _ = ((k ^ 2 : ℕ) : ℤ) * (Fintype.card α : ℤ) := by push_cast; ring
  linarith

/-- Convert the signed-advantage bound into the standard weighted-accuracy inequality
`Pr_M[h(x) = f(x)] ≤ 1/2 + ε` (in division-free integer form). -/
lemma weighted_accuracy_of_advantage {α : Type*} [Fintype α] [DecidableEq α]
    (f h : α → Bool) (w : α → ℤ) (e₁ e₂ : ℕ)
    (hadv : (e₂ : ℤ) * ∑ x, w x * agreeSign (h x) (f x) ≤ 2 * (e₁ : ℤ) * ∑ x, w x) :
    2 * (e₂ : ℤ) * (∑ x ∈ Finset.univ.filter (fun x : α => h x = f x), w x) ≤
      ((e₂ : ℤ) + 2 * (e₁ : ℤ)) * ∑ x, w x := by
  have hsum_split :
      ∑ x : α, w x =
        (∑ x ∈ Finset.univ.filter (fun x : α => h x = f x), w x) +
          (∑ x ∈ Finset.univ.filter (fun x : α => ¬h x = f x), w x) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α => h x = f x) w).symm
  have hsign_split :
      ∑ x : α, w x * agreeSign (h x) (f x) =
        (∑ x ∈ Finset.univ.filter (fun x : α => h x = f x), w x) -
          (∑ x ∈ Finset.univ.filter (fun x : α => ¬h x = f x), w x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α => h x = f x)]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : α => h x = f x),
        w x * agreeSign (h x) (f x) =
        ∑ x ∈ Finset.univ.filter (fun x : α => h x = f x), w x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [agreeSign, hx]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : α => ¬h x = f x),
        w x * agreeSign (h x) (f x) =
        -(∑ x ∈ Finset.univ.filter (fun x : α => ¬h x = f x), w x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [agreeSign, hx]
    rw [h1, h2]
    ring
  nlinarith

/-- Weighted-accuracy form of `impagliazzo_hardcore_measure`, additionally guaranteeing that the
hardcore measure has strictly positive total weight (`0 < ∑ x, w x`). -/
theorem impagliazzo_hardcore_accuracy
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (f : α → Bool) (𝒞 : Set (α → Bool))
    (d₁ d₂ e₁ e₂ k : ℕ) (hd₂ : 0 < d₂) (he₂ : 0 < e₂) (hk : 0 < k)
    (hstep : d₂ * e₂ ≤ 2 * d₁ * e₁ * k)
    (hhard : ∀ (t : ℕ) (cs : Fin t → α → Bool), t ≤ k ^ 2 → (∀ j, cs j ∈ 𝒞) →
      d₁ * Fintype.card α ≤ d₂ * (Finset.univ.filter fun x => majOfPreds cs x ≠ f x).card) :
    ∃ w : α → ℤ,
      (∀ x, 0 ≤ w x ∧ w x ≤ k) ∧
      0 < ∑ x, w x ∧
      (d₁ : ℤ) * (k : ℤ) * (Fintype.card α : ℤ) ≤ (d₂ : ℤ) * ∑ x, w x ∧
      ∀ h ∈ 𝒞, 2 * (e₂ : ℤ) * (∑ x ∈ Finset.univ.filter (fun x => h x = f x), w x) ≤
        ((e₂ : ℤ) + 2 * (e₁ : ℤ)) * ∑ x, w x := by
  obtain ⟨w, hbounds, hdense, hadv⟩ :=
    impagliazzo_hardcore_measure f 𝒞 d₁ d₂ e₁ e₂ k hd₂ he₂ hk hstep hhard
  have hd₁_pos : 0 < d₁ := by
    by_contra h
    have hd1_zero : d₁ = 0 := by omega
    subst hd1_zero
    have : 0 < d₂ * e₂ := Nat.mul_pos hd₂ he₂
    omega
  have hsum_pos : 0 < ∑ x, w x := by
    have hpos_lhs : (0 : ℤ) < (d₁ : ℤ) * (k : ℤ) * (Fintype.card α : ℤ) := by
      have h1 : (0 : ℤ) < (d₁ : ℤ) := by exact_mod_cast hd₁_pos
      have h2 : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
      have h3 : (0 : ℤ) < (Fintype.card α : ℤ) := by exact_mod_cast Fintype.card_pos (α := α)
      positivity
    have hd₂_pos : (0 : ℤ) < (d₂ : ℤ) := by exact_mod_cast hd₂
    nlinarith
  exact ⟨w, hbounds, hsum_pos, hdense, fun h hh =>
    weighted_accuracy_of_advantage f h w e₁ e₂ (hadv h hh)⟩

end AbstractHardcore

section CircuitInstantiation

/-- Construct a straight-line `CircuitGate` majority circuit of `t` circuits of size `≤ s'`,
reusing `parallelCircuits` and `buildThreshold` from `BPPSubsetInPPoly.lean`. -/
theorem circuit_majority_exists {n t s' : ℕ} (cs : Fin t → List CircuitGate × ℕ)
    (hout : ∀ j, (cs j).2 < (cs j).1.length) (hsize : ∀ j, (cs j).1.length ≤ s') :
    ∃ gs : List CircuitGate, ∃ out : ℕ,
      out < gs.length ∧
      gs.length ≤ t * s' + 2 + 2 * t * (t / 2 + 1) ∧
      ∀ inp : Fin n → Bool,
        circuitEvalAt inp gs out =
          majOfPreds (fun j x => circuitEvalAt x (cs j).1 (cs j).2) inp := by
  let par := parallelCircuits t cs
  let m := t / 2 + 1
  let thr := buildThreshold par.1 m t par.2
  refine ⟨thr.1, thr.2 m, buildThreshold_wire_lt par.1 m t par.2 m le_rfl, ?_, ?_⟩
  · obtain ⟨extra, heq, hextra⟩ := buildThreshold_eq_append par.1 m t par.2
    have hpar_len : par.1.length ≤ t * s' := parallelCircuits_length t cs s' hsize
    change thr.1.length ≤ t * s' + 2 + 2 * t * (t / 2 + 1)
    dsimp only [thr]
    rw [heq, List.length_append, hextra]
    dsimp only [m]
    omega
  · intro inp
    have hws : ∀ j : Fin t, par.2 j < par.1.length := parallelCircuits_wire_lt t cs hout
    have heval := buildThreshold_eval inp par.1 m t par.2 hws m le_rfl
    change circuitEvalAt inp thr.1 (thr.2 m) = _
    dsimp only [thr]
    rw [heval]
    unfold majOfPreds
    have hfilt :
        (Finset.univ.filter fun j : Fin t => circuitEvalAt inp par.1 (par.2 j) = true) =
          (Finset.univ.filter fun j : Fin t =>
            circuitEvalAt inp (cs j).1 (cs j).2 = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [parallelCircuits_eval inp t cs hout j]
    rw [hfilt]

/-- **Impagliazzo's Hardcore Lemma for Straight-Line Boolean Circuits (`CircuitGate`)**:
If no straight-line `CircuitGate` circuit of size at most `k² * s' + k⁴ + 2 * k² + 2` computes `f`
on more than a `1 - d₁ / d₂` fraction of `{0, 1}ⁿ`, then there exists a `(d₁ / d₂)`-dense hardcore
measure `w : (Fin n → Bool) → ℤ` (`0 ≤ w x ≤ k`) on which every circuit of size at most `s'` has
signed advantage at most `e₁ / e₂`. -/
theorem impagliazzo_hardcore_circuit
    {n s' d₁ d₂ e₁ e₂ k : ℕ} (hd₂ : 0 < d₂) (he₂ : 0 < e₂) (hk : 0 < k)
    (hstep : d₂ * e₂ ≤ 2 * d₁ * e₁ * k)
    (f : (Fin n → Bool) → Bool)
    (hhard : ∀ (gs : List CircuitGate) (out : ℕ), out < gs.length →
      gs.length ≤ k ^ 2 * s' + k ^ 4 + 2 * k ^ 2 + 2 →
      d₁ * 2 ^ n ≤ d₂ * (Finset.univ.filter fun inp : Fin n → Bool =>
        circuitEvalAt inp gs out ≠ f inp).card) :
    ∃ w : (Fin n → Bool) → ℤ,
      (∀ x, 0 ≤ w x ∧ w x ≤ k) ∧
      (d₁ : ℤ) * (k : ℤ) * (2 ^ n : ℤ) ≤ (d₂ : ℤ) * ∑ x, w x ∧
      ∀ (gs : List CircuitGate) (out : ℕ), out < gs.length → gs.length ≤ s' →
        (e₂ : ℤ) * ∑ x, w x * agreeSign (circuitEvalAt x gs out) (f x) ≤
          2 * (e₁ : ℤ) * ∑ x, w x := by
  let 𝒞 : Set ((Fin n → Bool) → Bool) :=
    { g | ∃ (gs : List CircuitGate) (out : ℕ),
      out < gs.length ∧ gs.length ≤ s' ∧ ∀ inp, circuitEvalAt inp gs out = g inp }
  have hhard_abs : ∀ (t : ℕ) (cs : Fin t → (Fin n → Bool) → Bool), t ≤ k ^ 2 → (∀ j, cs j ∈ 𝒞) →
      d₁ * Fintype.card (Fin n → Bool) ≤
        d₂ * (Finset.univ.filter fun x => majOfPreds cs x ≠ f x).card := by
    intro t cs ht hmem
    choose gs out hout hsize heq using hmem
    obtain ⟨Mgs, Mout, hMout, hMlen, hMeval⟩ :=
      circuit_majority_exists (n := n) (fun j => (gs j, out j)) hout hsize
    have hMlen' : Mgs.length ≤ k ^ 2 * s' + k ^ 4 + 2 * k ^ 2 + 2 := by
      have h1 : t * s' ≤ k ^ 2 * s' := Nat.mul_le_mul_right s' ht
      have h2 : 2 * (t / 2 + 1) ≤ t + 2 := by omega
      have h3 : 2 * t * (t / 2 + 1) ≤ t * (t + 2) := by
        calc 2 * t * (t / 2 + 1) = t * (2 * (t / 2 + 1)) := by ring
          _ ≤ t * (t + 2) := Nat.mul_le_mul_left t h2
      have h4 : t * (t + 2) ≤ k ^ 2 * (k ^ 2 + 2) :=
        Nat.mul_le_mul ht (by omega)
      have h5 : k ^ 2 * (k ^ 2 + 2) = k ^ 4 + 2 * k ^ 2 := by ring
      omega
    have hcard_eq : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    rw [hcard_eq]
    have hcircuit := hhard Mgs Mout hMout hMlen'
    have hfilter_eq :
        (Finset.univ.filter fun inp : Fin n → Bool => circuitEvalAt inp Mgs Mout ≠ f inp) =
          (Finset.univ.filter fun inp : Fin n → Bool => majOfPreds cs inp ≠ f inp) := by
      ext inp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hMeval inp]
      have hfn : (fun j x => circuitEvalAt x (gs j) (out j)) = cs := by
        ext j x
        exact heq j x
      rw [hfn]
    rwa [hfilter_eq] at hcircuit
  obtain ⟨w, hbounds, hdense, hadv⟩ :=
    impagliazzo_hardcore_measure f 𝒞 d₁ d₂ e₁ e₂ k hd₂ he₂ hk hstep hhard_abs
  have hcard_eq : (Fintype.card (Fin n → Bool) : ℤ) = (2 ^ n : ℤ) := by simp
  rw [hcard_eq] at hdense
  refine ⟨w, hbounds, hdense, fun gs out hout hlen => ?_⟩
  exact hadv (fun x => circuitEvalAt x gs out) ⟨gs, out, hout, hlen, fun _ => rfl⟩

/-- Weighted-accuracy form of `impagliazzo_hardcore_circuit`: on the constructed `(d₁ / d₂)`-dense
hardcore measure (`0 < ∑ x, w x`), every `CircuitGate` circuit of size `≤ s'` agrees with `f` on
at most a `1/2 + e₁ / e₂` fraction of total weight. -/
theorem impagliazzo_hardcore_circuit_accuracy
    {n s' d₁ d₂ e₁ e₂ k : ℕ} (hd₂ : 0 < d₂) (he₂ : 0 < e₂) (hk : 0 < k)
    (hstep : d₂ * e₂ ≤ 2 * d₁ * e₁ * k)
    (f : (Fin n → Bool) → Bool)
    (hhard : ∀ (gs : List CircuitGate) (out : ℕ), out < gs.length →
      gs.length ≤ k ^ 2 * s' + k ^ 4 + 2 * k ^ 2 + 2 →
      d₁ * 2 ^ n ≤ d₂ * (Finset.univ.filter fun inp : Fin n → Bool =>
        circuitEvalAt inp gs out ≠ f inp).card) :
    ∃ w : (Fin n → Bool) → ℤ,
      (∀ x, 0 ≤ w x ∧ w x ≤ k) ∧
      0 < ∑ x, w x ∧
      (d₁ : ℤ) * (k : ℤ) * (2 ^ n : ℤ) ≤ (d₂ : ℤ) * ∑ x, w x ∧
      ∀ (gs : List CircuitGate) (out : ℕ), out < gs.length → gs.length ≤ s' →
        2 * (e₂ : ℤ) * (∑ x ∈ Finset.univ.filter (fun x => circuitEvalAt x gs out = f x), w x) ≤
          ((e₂ : ℤ) + 2 * (e₁ : ℤ)) * ∑ x, w x := by
  obtain ⟨w, hbounds, hdense, hadv⟩ :=
    impagliazzo_hardcore_circuit hd₂ he₂ hk hstep f hhard
  have hd₁_pos : 0 < d₁ := by
    by_contra h
    have hd1_zero : d₁ = 0 := by omega
    subst hd1_zero
    have : 0 < d₂ * e₂ := Nat.mul_pos hd₂ he₂
    omega
  have hsum_pos : 0 < ∑ x, w x := by
    have hpos_lhs : (0 : ℤ) < (d₁ : ℤ) * (k : ℤ) * (2 ^ n : ℤ) := by
      have h1 : (0 : ℤ) < (d₁ : ℤ) := by exact_mod_cast hd₁_pos
      have h2 : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
      positivity
    have hd₂_pos : (0 : ℤ) < (d₂ : ℤ) := by exact_mod_cast hd₂
    nlinarith
  exact ⟨w, hbounds, hsum_pos, hdense, fun gs out hout hlen =>
    weighted_accuracy_of_advantage f (fun x => circuitEvalAt x gs out) w e₁ e₂
      (hadv gs out hout hlen)⟩

end CircuitInstantiation

end ComplexityTheory
