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
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Valiant–Vazirani Isolation Lemma

This file formalizes the Valiant–Vazirani (1986) randomized isolation lemma via
pairwise-independent hashing:

1. `isolation_of_pairwise_independent`: Abstract Bonferroni lower bound showing that for any
   uniform, pairwise-independent finite hash family `H` into a codomain of size `M` and any
   nonempty subset `S` with `2 * |S| ≤ M ≤ 4 * |S|`, at least `1/8` of all hash functions
   isolate a unique element of `S` at a target value `y₀`.
2. `affineHash_uniform` and `affineHash_pairwise_indep`: Exact uniformity and pairwise
   independence of affine linear hash functions `h_{A,b}(x) = A *ᵥ x + b` from `𝔽₂ⁿ` to `𝔽₂ᵏ`.
3. `valiant_vazirani_fixed_k`: For any nonempty `S ⊆ 𝔽₂ⁿ` and `k = Nat.log 2 |S| + 2`, at
   least `1/8` of affine hash functions isolate a unique element of `S` in their kernel.
4. `valiant_vazirani_unknown_size`: Averaging uniformly over `k ∈ {2, ..., n + 2}` isolates a
   unique element of any nonempty `S ⊆ 𝔽₂ⁿ` with probability at least `1 / (8 * (n + 1))`.

*References:*
- Leslie G. Valiant and Vijay V. Vazirani. *NP is as easy as detecting unique solutions*.
  Theoretical Computer Science, 47(1):85–93, 1986 (STOC 1985).
- Sanjeev Arora and Boaz Barak. *Computational Complexity: A Modern Approach*.
  Cambridge University Press, 2009, Lemma 17.19.
-/

@[expose] public section

namespace ComplexityTheory

section AbstractPairwiseIsolation

/-- **Abstract Pairwise-Independent Isolation Lemma (Bonferroni Lower Bound, Integer Form):**
If a finite hash family `H` of maps `α → β` (`M = |β| > 0`) is uniform on singletons and
pairwise independent on distinct points (`M * |H_x| = |H|` and `M^2 * |H_{x,y}| = |H|`),
and a subset `S ⊆ α` satisfies `2 * |S| ≤ M ≤ 4 * |S|`, then at least `1/8` of all hash
functions isolate a unique element of `S` at `y₀`. -/
theorem isolation_of_pairwise_independent
    {α β H : Type*} [Fintype H] [DecidableEq α] [DecidableEq β]
    (eval : H → α → β) (M : ℕ) (hM : 0 < M) (y₀ : β)
    (hunif : ∀ x : α, M * (Finset.univ.filter fun h : H => eval h x = y₀).card = Fintype.card H)
    (hpair : ∀ x y : α, x ≠ y →
      M * M * (Finset.univ.filter fun h : H => eval h x = y₀ ∧ eval h y = y₀).card =
        Fintype.card H)
    (S : Finset α) (hlo : M ≤ 4 * S.card) (hhi : 2 * S.card ≤ M) :
    Fintype.card H ≤
      8 * (Finset.univ.filter fun h : H => (S.filter fun x => eval h x = y₀).card = 1).card := by
  classical
  let E : α → Finset H := fun x => Finset.univ.filter fun h : H => eval h x = y₀
  let U : α → Finset H := fun x =>
    Finset.univ.filter fun h : H => S.filter (fun z => eval h z = y₀) = {x}
  let iso : Finset H :=
    Finset.univ.filter fun h : H => (S.filter fun x => eval h x = y₀).card = 1
  -- The singleton-isolation sets `U x` partition `iso`.
  have hdisj : Set.PairwiseDisjoint (S : Set α) U := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun h hx hy => hxy ?_
    rw [Finset.mem_filter] at hx hy
    have hEq : ({x} : Finset α) = {y} := hx.2.symm.trans hy.2
    exact Finset.singleton_injective hEq
  have hiso_eq : iso = S.biUnion U := by
    ext h
    simp only [iso, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.card_eq_one]
    constructor
    · rintro ⟨x, hx⟩
      have hxS : x ∈ S := by
        have hxmem : x ∈ S.filter (fun z => eval h z = y₀) := by rw [hx]; simp
        exact (Finset.mem_filter.mp hxmem).1
      exact ⟨x, hxS, hx⟩
    · rintro ⟨x, _, hx⟩
      exact ⟨x, hx⟩
  have hiso_card : iso.card = ∑ x ∈ S, (U x).card := by
    rw [hiso_eq, Finset.card_biUnion hdisj]
  -- Per-element Bonferroni bound: `E x ⊆ U x ∪ ⋃_{y ∈ S.erase x} (E x ∩ E y)`.
  have hper : ∀ x ∈ S,
      M * Fintype.card H + Fintype.card H ≤
        M * M * (U x).card + S.card * Fintype.card H := by
    intro x hx
    have hsub : E x ⊆ U x ∪ (S.erase x).biUnion (fun y => E x ∩ E y) := by
      intro h hh
      by_cases hU : h ∈ U x
      · exact Finset.mem_union_left _ hU
      · refine Finset.mem_union_right _ ?_
        have hx_eval : eval h x = y₀ := (Finset.mem_filter.mp hh).2
        have hne_sing : S.filter (fun z => eval h z = y₀) ≠ {x} := by
          intro hEq
          exact hU (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hEq⟩)
        have hsub_sing : {x} ⊆ S.filter (fun z => eval h z = y₀) := by
          intro z hz
          rw [Finset.mem_singleton] at hz
          subst hz
          exact Finset.mem_filter.mpr ⟨hx, hx_eval⟩
        have hssub : {x} ⊂ S.filter (fun z => eval h z = y₀) :=
          lt_of_le_of_ne hsub_sing hne_sing.symm
        obtain ⟨y, hyF, hynx⟩ := Finset.exists_of_ssubset hssub
        rw [Finset.mem_singleton] at hynx
        rw [Finset.mem_filter] at hyF
        refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨hynx, hyF.1⟩, ?_⟩
        exact Finset.mem_inter.mpr ⟨hh, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hyF.2⟩⟩
    have hcard_le : (E x).card ≤ (U x).card + ∑ y ∈ S.erase x, (E x ∩ E y).card := by
      calc (E x).card
          ≤ (U x ∪ (S.erase x).biUnion (fun y => E x ∩ E y)).card := Finset.card_le_card hsub
        _ ≤ (U x).card + ((S.erase x).biUnion (fun y => E x ∩ E y)).card := Finset.card_union_le _ _
        _ ≤ (U x).card + ∑ y ∈ S.erase x, (E x ∩ E y).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
    have hmul := Nat.mul_le_mul_left (M * M) hcard_le
    rw [mul_add, Finset.mul_sum] at hmul
    have hE_eq : M * M * (E x).card = M * Fintype.card H := by
      calc M * M * (E x).card = M * (M * (E x).card) := by ring
        _ = M * Fintype.card H := by rw [hunif x]
    have hsum_eq : ∑ y ∈ S.erase x, M * M * (E x ∩ E y).card =
        (S.erase x).card * Fintype.card H := by
      have hterm : ∀ y ∈ S.erase x, M * M * (E x ∩ E y).card = Fintype.card H := by
        intro y hy
        have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        have hinter : E x ∩ E y =
            Finset.univ.filter (fun h : H => eval h x = y₀ ∧ eval h y = y₀) := by
          ext h
          simp [E]
        rw [hinter]
        exact hpair x y hxy
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rw [hE_eq, hsum_eq] at hmul
    have herase_add : (S.erase x).card + 1 = S.card := by
      rw [Finset.card_erase_of_mem hx]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx⟩)
    have hS_mul : (S.erase x).card * Fintype.card H + Fintype.card H =
        S.card * Fintype.card H := by
      calc (S.erase x).card * Fintype.card H + Fintype.card H
          = ((S.erase x).card + 1) * Fintype.card H := by ring
        _ = S.card * Fintype.card H := by rw [herase_add]
    linarith
  -- Sum per-element bounds over `x ∈ S`.
  have hsum := Finset.sum_le_sum hper
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    ← hiso_card] at hsum
  -- Algebraic key: for `2s ≤ M ≤ 4s`, `M² + 8s² ≤ 6sM ≤ 8s(M + 1)`.
  have hquad : M * M + 8 * (S.card * S.card) ≤ 8 * (S.card * M + S.card) := by
    have h1 : (4 * S.card : ℤ) - M ≥ 0 := by omega
    have h2 : (M : ℤ) - 2 * S.card ≥ 0 := by omega
    have hprod : ((4 * S.card : ℤ) - M) * ((M : ℤ) - 2 * S.card) ≥ 0 := mul_nonneg h1 h2
    have hZ : (M : ℤ) * M + 8 * (S.card * S.card) ≤ 8 * (S.card * M + S.card) := by
      nlinarith
    exact_mod_cast hZ
  have hMM_H : M * M * Fintype.card H ≤ M * M * (8 * iso.card) := by
    have h8 : 8 * (S.card * (M * Fintype.card H) + S.card * Fintype.card H) ≤
        8 * (M * M * iso.card + S.card * (S.card * Fintype.card H)) :=
      Nat.mul_le_mul_left 8 hsum
    have hmul_quad : (M * M + 8 * (S.card * S.card)) * Fintype.card H ≤
        8 * (S.card * M + S.card) * Fintype.card H :=
      Nat.mul_le_mul_right _ hquad
    nlinarith
  exact Nat.le_of_mul_le_mul_left hMM_H (Nat.mul_pos hM hM)

end AbstractPairwiseIsolation

section AffineF2Hashing

/-- Parameter space for affine linear hash functions `h_{A,b}(x) = A *ᵥ x + b`
from `𝔽₂ⁿ` to `𝔽₂ᵏ`. -/
abbrev AffineHash (n k : ℕ) := Matrix (Fin k) (Fin n) (ZMod 2) × (Fin k → ZMod 2)

/-- Evaluate an affine linear hash function over `𝔽₂`. -/
def AffineHash.eval {n k : ℕ} (h : AffineHash n k) (x : Fin n → ZMod 2) : Fin k → ZMod 2 :=
  h.1.mulVec x + h.2

/-- Add a vector `u` into column `j₀` of a matrix `A`. -/
private def addCol {n k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) (j₀ : Fin n)
    (u : Fin k → ZMod 2) : Matrix (Fin k) (Fin n) (ZMod 2) :=
  fun i j => if j = j₀ then A i j + u i else A i j

private lemma addCol_addCol {n k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) (j₀ : Fin n)
    (u v : Fin k → ZMod 2) :
    addCol (addCol A j₀ u) j₀ v = addCol A j₀ (u + v) := by
  ext i j
  by_cases hj : j = j₀ <;> simp [addCol, hj, add_assoc]

private lemma addCol_zero {n k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) (j₀ : Fin n) :
    addCol A j₀ 0 = A := by
  ext i j
  by_cases hj : j = j₀ <;> simp [addCol, hj]

private lemma addCol_mulVec {n k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2)) (j₀ : Fin n)
    (u : Fin k → ZMod 2) (z : Fin n → ZMod 2) :
    (addCol A j₀ u).mulVec z = A.mulVec z + fun i => u i * z j₀ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, addCol]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  simp only [↓reduceIte]
  have herase :
      ∑ j ∈ Finset.univ.erase j₀, (if j = j₀ then A i j + u i else A i j) * z j =
        ∑ j ∈ Finset.univ.erase j₀, A i j * z j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  rw [herase]
  ring

private lemma zmod2_sub_eq_one_of_ne {a b : ZMod 2} (hne : a ≠ b) : b - a = 1 := by
  revert a b hne
  decide

/-- **Single-Point Uniformity of Affine `𝔽₂` Hashes:**
For every `x ∈ 𝔽₂ⁿ` and `y ∈ 𝔽₂ᵏ`, `2^k * #{h | h(x) = y} = |AffineHash n k|`. -/
theorem affineHash_uniform (n k : ℕ) (x : Fin n → ZMod 2) (y : Fin k → ZMod 2) :
    2 ^ k * (Finset.univ.filter fun h : AffineHash n k => h.eval x = y).card =
      Fintype.card (AffineHash n k) := by
  let Good := {h : AffineHash n k // h.eval x = y}
  let Φ : (Fin k → ZMod 2) × Good ≃ AffineHash n k :=
    { toFun := fun p => (p.2.1.1, p.2.1.2 + p.1)
      invFun := fun h =>
        (h.1.mulVec x + h.2 - y,
          ⟨(h.1, y - h.1.mulVec x), by
            ext i; simp [AffineHash.eval]⟩)
      left_inv := by
        rintro ⟨u, ⟨⟨A, b⟩, hAb⟩⟩
        have hb : b = y - A.mulVec x := by
          have : A.mulVec x + b = y := hAb
          ext i
          have hi := congrFun this i
          simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
          linear_combination hi
        refine Prod.ext ?_ ?_
        · ext i
          have hi := congrFun hAb i
          simp only [AffineHash.eval, Pi.add_apply, Pi.sub_apply] at hi ⊢
          linear_combination hi
        · apply Subtype.ext
          exact Prod.ext rfl hb.symm
      right_inv := by
        rintro ⟨A, b⟩
        refine Prod.ext rfl ?_
        ext i
        simp only [Pi.add_apply, Pi.sub_apply]
        ring }
  have hcard := Fintype.card_congr Φ
  have hgood : Fintype.card Good =
      (Finset.univ.filter fun h : AffineHash n k => h.eval x = y).card := by
    rw [Fintype.card_subtype]
  simpa [Fintype.card_prod, Fintype.card_fun, ZMod.card, hgood] using hcard

/-- **Pairwise Independence of Affine `𝔽₂` Hashes:**
For any distinct `x₁ ≠ x₂` in `𝔽₂ⁿ` and `y₁, y₂ ∈ 𝔽₂ᵏ`,
`2^k * 2^k * #{h | h(x₁) = y₁ ∧ h(x₂) = y₂} = |AffineHash n k|`. -/
theorem affineHash_pairwise_indep (n k : ℕ) {x₁ x₂ : Fin n → ZMod 2} (hne : x₁ ≠ x₂)
    (y₁ y₂ : Fin k → ZMod 2) :
    2 ^ k * 2 ^ k *
      (Finset.univ.filter fun h : AffineHash n k => h.eval x₁ = y₁ ∧ h.eval x₂ = y₂).card =
      Fintype.card (AffineHash n k) := by
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, x₁ j₀ ≠ x₂ j₀ := Function.ne_iff.mp hne
  let d : Fin n → ZMod 2 := x₂ - x₁
  have hd : d j₀ = 1 := zmod2_sub_eq_one_of_ne hj₀
  let Good := {h : AffineHash n k // h.eval x₁ = y₁ ∧ h.eval x₂ = y₂}
  let Φ : (Fin k → ZMod 2) × (Fin k → ZMod 2) × Good ≃ AffineHash n k :=
    { toFun := fun ⟨u, v, ⟨⟨A, b⟩, _⟩⟩ =>
        (addCol A j₀ u, b + v - fun i => u i * x₁ j₀)
      invFun := fun ⟨A', b'⟩ =>
        let u := A'.mulVec d - (y₂ - y₁)
        let v := A'.mulVec x₁ + b' - y₁
        let A := addCol A' j₀ (-u)
        let b := y₁ - A.mulVec x₁
        (u, v, ⟨(A, b), by
          constructor
          · ext i; simp [AffineHash.eval, b]
          · have hAd : A.mulVec d = y₂ - y₁ := by
              rw [show A = addCol A' j₀ (-u) from rfl, addCol_mulVec]
              ext i
              simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, hd, mul_one, u]
              ring
            have hmul_sub : A.mulVec x₂ - A.mulVec x₁ = A.mulVec d := by
              rw [← Matrix.mulVec_sub]
            ext i
            have h1 := congrFun hAd i
            have h2 := congrFun hmul_sub i
            simp only [AffineHash.eval, Pi.add_apply, Pi.sub_apply, b] at h1 h2 ⊢
            linear_combination h1 + h2⟩)
      left_inv := by
        rintro ⟨u, v, ⟨⟨A, b⟩, ⟨h1, h2⟩⟩⟩
        have hAd : A.mulVec d = y₂ - y₁ := by
          have hsub : A.mulVec x₂ - A.mulVec x₁ = A.mulVec d := by
            rw [← Matrix.mulVec_sub]
          ext i
          have hi1 := congrFun h1 i
          have hi2 := congrFun h2 i
          have his := congrFun hsub i
          simp only [AffineHash.eval, Pi.add_apply, Pi.sub_apply] at hi1 hi2 his ⊢
          linear_combination hi2 - hi1 - his
        have hu_eq : (addCol A j₀ u).mulVec d - (y₂ - y₁) = u := by
          rw [addCol_mulVec, hAd]
          ext i
          simp only [Pi.add_apply, Pi.sub_apply, hd, mul_one]
          ring
        have hv_eq :
            (addCol A j₀ u).mulVec x₁ + (b + v - fun i => u i * x₁ j₀) - y₁ = v := by
          rw [addCol_mulVec]
          ext i
          have hi1 := congrFun h1 i
          simp only [AffineHash.eval, Pi.add_apply, Pi.sub_apply] at hi1 ⊢
          linear_combination hi1
        refine Prod.ext hu_eq (Prod.ext hv_eq ?_)
        apply Subtype.ext
        have hA_eq : addCol (addCol A j₀ u) j₀ (-((addCol A j₀ u).mulVec d - (y₂ - y₁))) = A := by
          rw [hu_eq, addCol_addCol, add_neg_cancel, addCol_zero]
        refine Prod.ext hA_eq ?_
        dsimp only
        rw [hA_eq]
        ext i
        have hi1 := congrFun h1 i
        simp only [AffineHash.eval, Pi.add_apply, Pi.sub_apply] at hi1 ⊢
        linear_combination -hi1
      right_inv := by
        rintro ⟨A', b'⟩
        simp only
        have hA_eq :
            addCol (addCol A' j₀ (-(A'.mulVec d - (y₂ - y₁)))) j₀ (A'.mulVec d - (y₂ - y₁)) = A' := by
          rw [addCol_addCol, neg_add_cancel, addCol_zero]
        refine Prod.ext hA_eq ?_
        rw [addCol_mulVec]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
        ring }
  have hcard := Fintype.card_congr Φ
  have hgood : Fintype.card Good =
      (Finset.univ.filter fun h : AffineHash n k => h.eval x₁ = y₁ ∧ h.eval x₂ = y₂).card := by
    rw [Fintype.card_subtype]
  simpa [Fintype.card_prod, Fintype.card_fun, ZMod.card, hgood, mul_assoc] using hcard

/-- **Valiant–Vazirani (1986) Isolation Lemma (Fixed Optimal Dimension `k`):**
For any nonempty `S ⊆ 𝔽₂ⁿ`, setting `k := Nat.log 2 |S| + 2` (so `2 ≤ k ≤ n + 2`),
at least `1/8` of all affine hash functions `h : 𝔽₂ⁿ → 𝔽₂ᵏ` isolate a unique element of `S`
in their kernel `{x ∈ S | h(x) = 0}`. -/
theorem valiant_vazirani_fixed_k (n : ℕ) (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty) :
    let k := Nat.log 2 S.card + 2
    Fintype.card (AffineHash n k) ≤
      8 * (Finset.univ.filter fun h : AffineHash n k =>
        (S.filter fun x => h.eval x = 0).card = 1).card := by
  intro k
  have hScard_pos : 0 < S.card := Finset.card_pos.mpr hS
  have hS_ne : S.card ≠ 0 := Nat.pos_iff_ne_zero.mp hScard_pos
  have hpow_le : 2 ^ Nat.log 2 S.card ≤ S.card := Nat.pow_log_le_self 2 hS_ne
  have hlt_pow : S.card < 2 ^ (Nat.log 2 S.card + 1) := Nat.lt_pow_succ_log_self (by decide) S.card
  have hlo : 2 ^ k ≤ 4 * S.card := by
    have hk : 2 ^ k = 4 * 2 ^ Nat.log 2 S.card := by
      dsimp only [k]; rw [pow_add]; ring
    rw [hk]
    exact Nat.mul_le_mul_left 4 hpow_le
  have hhi : 2 * S.card ≤ 2 ^ k := by
    have hk : 2 ^ k = 2 * 2 ^ (Nat.log 2 S.card + 1) := by
      dsimp only [k]
      rw [show Nat.log 2 S.card + 2 = (Nat.log 2 S.card + 1) + 1 by omega, pow_succ]
      ring
    rw [hk]
    exact Nat.mul_le_mul_left 2 (Nat.le_of_lt hlt_pow)
  exact isolation_of_pairwise_independent
    (fun h : AffineHash n k => h.eval) (2 ^ k) (by positivity) 0
    (fun x => affineHash_uniform n k x 0)
    (fun x y hxy => affineHash_pairwise_indep n k hxy 0 0)
    S hlo hhi

/-- **Valiant–Vazirani (1986) Isolation Lemma (Unknown `|S|`, Uniformly Chosen `k ∈ {2..n+2}`):**
Averaging over `k = j + 2` for `j : Fin (n + 1)`, the overall isolation probability is at
least `1 / (8 * (n + 1))` for every nonempty `S ⊆ 𝔽₂ⁿ`. -/
theorem valiant_vazirani_unknown_size (n : ℕ) (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty) :
    (1 : ℚ) / (8 * (n + 1)) ≤
      (∑ j : Fin (n + 1),
        ((Finset.univ.filter fun h : AffineHash n (j.val + 2) =>
          (S.filter fun x => h.eval x = 0).card = 1).card : ℚ) /
          (Fintype.card (AffineHash n (j.val + 2)) : ℚ)) / (n + 1) := by
  have hS_le : S.card ≤ 2 ^ n := by
    calc S.card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ S
      _ = 2 ^ n := by simp [ZMod.card]
  have hlog_le : Nat.log 2 S.card ≤ n := by
    calc Nat.log 2 S.card ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hS_le
      _ = n := Nat.log_pow (by decide) n
  let j₀ : Fin (n + 1) := ⟨Nat.log 2 S.card, Nat.lt_succ_of_le hlog_le⟩
  have hterm :
      (1 : ℚ) / 8 ≤
        ((Finset.univ.filter fun h : AffineHash n (j₀.val + 2) =>
          (S.filter fun x => h.eval x = 0).card = 1).card : ℚ) /
          (Fintype.card (AffineHash n (j₀.val + 2)) : ℚ) := by
    have hcard_pos : 0 < Fintype.card (AffineHash n (j₀.val + 2)) := Fintype.card_pos
    have hcard_q : (0 : ℚ) < (Fintype.card (AffineHash n (j₀.val + 2)) : ℚ) :=
      Nat.cast_pos.mpr hcard_pos
    have hvv := valiant_vazirani_fixed_k n S hS
    have hvv_q : (Fintype.card (AffineHash n (j₀.val + 2)) : ℚ) ≤
        8 * ((Finset.univ.filter fun h : AffineHash n (j₀.val + 2) =>
          (S.filter fun x => h.eval x = 0).card = 1).card : ℚ) := by
      exact_mod_cast hvv
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 8) hcard_q]
    linarith
  let p : Fin (n + 1) → ℚ := fun j =>
    ((Finset.univ.filter fun h : AffineHash n (j.val + 2) =>
      (S.filter fun x => h.eval x = 0).card = 1).card : ℚ) /
      (Fintype.card (AffineHash n (j.val + 2)) : ℚ)
  have hsum_ge : (1 : ℚ) / 8 ≤ ∑ j : Fin (n + 1), p j :=
    hterm.trans (Finset.single_le_sum (f := p)
      (fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ j₀))
  have hn1 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  calc (1 : ℚ) / (8 * ((n : ℚ) + 1))
      = ((1 : ℚ) / 8) / ((n : ℚ) + 1) := (div_div (1 : ℚ) 8 ((n : ℚ) + 1)).symm
    _ ≤ (∑ j : Fin (n + 1), p j) / ((n : ℚ) + 1) :=
        div_le_div_of_nonneg_right hsum_ge (le_of_lt hn1)

end AffineF2Hashing

end ComplexityTheory
