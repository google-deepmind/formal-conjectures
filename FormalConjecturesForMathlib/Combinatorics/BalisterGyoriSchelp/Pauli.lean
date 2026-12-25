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
/-
Copyright 2026 Chris Wiseman.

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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic
public import FormalConjecturesForMathlib.Combinatorics.BalisterGyoriSchelp.EvenFlag
public import FormalConjecturesForMathlib.Combinatorics.BalisterGyoriSchelp.SubsetAlg
public import FormalConjecturesForMathlib.Combinatorics.BalisterGyoriSchelp.Pfaffian

@[expose] public section

namespace BGS

/-- Sign `(-1)^b` in `ℤ` for `b : ZMod 2`. -/
def signInt (b : ZMod 2) : ℤ :=
  if b = 0 then 1 else -1

/-- Sign `(-1)^b` in `ℚ` for `b : ZMod 2`. -/
def signQ (b : ZMod 2) : ℚ :=
  if b = 0 then 1 else -1

@[simp] lemma signInt_zero : signInt 0 = 1 := rfl
@[simp] lemma signInt_one : signInt 1 = -1 := by decide
@[simp] lemma signQ_zero : signQ 0 = 1 := rfl
@[simp] lemma signQ_one : signQ 1 = -1 := by decide

lemma signInt_cast_rat (b : ZMod 2) : (signInt b : ℚ) = signQ b := by
  fin_cases b <;> decide

lemma signInt_add (a b : ZMod 2) : signInt (a + b) = signInt a * signInt b := by
  fin_cases a <;> fin_cases b <;> decide

lemma signQ_add (a b : ZMod 2) : signQ (a + b) = signQ a * signQ b := by
  rw [← signInt_cast_rat, ← signInt_cast_rat, ← signInt_cast_rat, signInt_add, Int.cast_mul]

lemma signInt_sq (a : ZMod 2) : signInt a * signInt a = 1 := by
  fin_cases a <;> decide

lemma signInt_abs_one (a : ZMod 2) : signInt a = 1 ∨ signInt a = -1 := by
  fin_cases a
  · left; rfl
  · right; decide

lemma vec2_add_self {s : ℕ} (x : Vec2 s) : x + x = 0 := by
  ext j; exact zmod2_add_self (x j)

lemma vec2_add_cancel_right {s : ℕ} (x y : Vec2 s) : x + y + y = x := by
  rw [add_assoc, vec2_add_self, add_zero]

lemma dot2_add_left {s : ℕ} (a b x : Vec2 s) : dot2 (a + b) x = dot2 a x + dot2 b x := by
  simp only [dot2, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot2_add_right {s : ℕ} (a x y : Vec2 s) : dot2 a (x + y) = dot2 a x + dot2 a y := by
  simp only [dot2, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot2_zero_left {s : ℕ} (x : Vec2 s) : dot2 0 x = 0 := by
  simp [dot2]

lemma dot2_zero_right {s : ℕ} (a : Vec2 s) : dot2 a 0 = 0 := by
  simp [dot2]

lemma dot2_stdBasis_left {s : ℕ} (k : Fin s) (x : Vec2 s) : dot2 (stdBasis k) x = x k := by
  simp only [dot2, stdBasis]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro h; exact (h (Finset.mem_univ k)).elim

lemma dot2_stdBasis_right {s : ℕ} (x : Vec2 s) (k : Fin s) : dot2 x (stdBasis k) = x k := by
  simp only [dot2, stdBasis]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro h; exact (h (Finset.mem_univ k)).elim

/-- Pauli matrix `M_a T_b` over `ℚ` on `Vec2 s`: `(M_a T_b)_{x, y} = (-1)^{a · x}` if `y = x + b`, else `0`. -/
def pauliOp {s : ℕ} (a b : Vec2 s) : Matrix (Vec2 s) (Vec2 s) ℚ :=
  fun x y => if y = x + b then signQ (dot2 a x) else 0

lemma pauliOp_isSkew {s : ℕ} {a b : Vec2 s} (h : dot2 a b = 1) :
    IsSkew (pauliOp a b) := by
  constructor
  · intro x y
    simp only [pauliOp]
    by_cases hxy : y = x + b
    · have hyx : x = y + b := by rw [hxy, vec2_add_cancel_right]
      rw [if_pos hyx, if_pos hxy, hxy, dot2_add_right, h, signQ_add, signQ_one]
      ring
    · have hyx : x ≠ y + b := fun h' => hxy (by rw [h', vec2_add_cancel_right])
      simp [hxy, hyx]
  · intro x
    simp only [pauliOp]
    have hne : x ≠ x + b := by
      intro hx
      have hb : b = 0 := by
        calc b = x + (x + b) := by rw [← add_assoc, vec2_add_self, zero_add]
          _ = x + x := by rw [← hx]
          _ = 0 := vec2_add_self x
      rw [hb, dot2_zero_right] at h
      exact absurd h (by decide)
    simp [hne]

lemma pauliOp_mul {s : ℕ} (a₁ b₁ a₂ b₂ : Vec2 s) :
    pauliOp a₁ b₁ * pauliOp a₂ b₂ = signQ (dot2 a₂ b₁) • pauliOp (a₁ + a₂) (b₁ + b₂) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliOp]
  rw [Finset.sum_eq_single (x + b₁)]
  · by_cases hy : y = x + (b₁ + b₂)
    · have hy' : y = x + b₁ + b₂ := by rwa [← add_assoc] at hy
      rw [if_pos rfl, if_pos hy', if_pos hy, dot2_add_right, dot2_add_left, signQ_add, signQ_add]
      ring
    · have hy' : y ≠ x + b₁ + b₂ := fun h => hy (by rwa [add_assoc] at h)
      simp [hy, hy']
  · intro z _ hne
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma pauliOp_sq_neg_one {s : ℕ} {a b : Vec2 s} (h : dot2 a b = 1) :
    pauliOp a b * pauliOp a b = -1 := by
  rw [pauliOp_mul, h, signQ_one, vec2_add_self, vec2_add_self]
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [pauliOp, dot2_zero_left]
  · simp [pauliOp, hxy, Ne.symm hxy]

lemma pauliOp_trace {s : ℕ} (a b : Vec2 s) :
    (pauliOp a b).trace = if a = 0 ∧ b = 0 then (2 ^ s : ℚ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, pauliOp]
  by_cases hb : b = 0
  · subst hb
    simp only [add_zero, ↓reduceIte, and_true]
    by_cases ha : a = 0
    · subst ha
      simp only [dot2_zero_left, signQ_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      have hcard : Fintype.card (Vec2 s) = 2 ^ s := by
        simp [Vec2, ZMod.card]
      rw [hcard]
      norm_cast
    · rw [if_neg ha]
      have hex : ∃ j : Fin s, a j ≠ 0 := by
        by_contra h
        push Not at h
        exact ha (funext h)
      rcases hex with ⟨j, hj⟩
      have hj1 : a j = 1 := zmod2_eq_one_of_ne_zero hj
      have hneg : ∑ x : Vec2 s, signQ (dot2 a x) = - ∑ x : Vec2 s, signQ (dot2 a x) := by
        let e : Vec2 s ≃ Vec2 s := Equiv.addRight (stdBasis j)
        calc ∑ x : Vec2 s, signQ (dot2 a x)
            = ∑ x : Vec2 s, signQ (dot2 a (x + stdBasis j)) :=
                (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
          _ = ∑ x : Vec2 s, - signQ (dot2 a x) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [dot2_add_right, dot2_stdBasis_right, hj1, signQ_add, signQ_one]
                ring
          _ = - ∑ x : Vec2 s, signQ (dot2 a x) := by rw [Finset.sum_neg_distrib]
      linarith
  · rw [if_neg (fun h => hb h.2)]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : x ≠ x + b := by
      intro hx
      apply hb
      calc b = x + (x + b) := by rw [← add_assoc, vec2_add_self, zero_add]
        _ = x + x := by rw [← hx]
        _ = 0 := vec2_add_self x
    simp [hne]

lemma pauliOp_ne_zero_imp_add_eq {s : ℕ} {a b x y : Vec2 s}
    (h : pauliOp a b x y ≠ 0) : x + y = b := by
  simp only [pauliOp] at h
  by_cases hy : y = x + b
  · rw [hy, ← add_assoc, vec2_add_self, zero_add]
  · simp [hy] at h

/-- Symplectic phase space `Vec2 s × Vec2 s`. -/
abbrev Symp (s : ℕ) := Vec2 s × Vec2 s

/-- Symplectic inner product on `Symp s`. -/
def omega {s : ℕ} (u w : Symp s) : ZMod 2 :=
  dot2 u.1 w.2 + dot2 w.1 u.2

lemma omega_self {s : ℕ} (u : Symp s) : omega u u = 0 :=
  zmod2_add_self _

lemma omega_comm {s : ℕ} (u w : Symp s) : omega u w = omega w u :=
  add_comm _ _

lemma omega_add_left {s : ℕ} (u₁ u₂ w : Symp s) :
    omega (u₁ + u₂) w = omega u₁ w + omega u₂ w := by
  simp only [omega, Prod.fst_add, Prod.snd_add, dot2_add_left, dot2_add_right]
  ring

lemma omega_add_right {s : ℕ} (u w₁ w₂ : Symp s) :
    omega u (w₁ + w₂) = omega u w₁ + omega u w₂ := by
  rw [omega_comm, omega_add_left, omega_comm w₁, omega_comm w₂]

lemma omega_zero_left {s : ℕ} (w : Symp s) : omega 0 w = 0 := by
  simp [omega, dot2_zero_left, dot2_zero_right]

lemma omega_zero_right {s : ℕ} (u : Symp s) : omega u 0 = 0 := by
  simp [omega, dot2_zero_left, dot2_zero_right]

lemma omega_sum_left {s : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Symp s) (w : Symp s) :
    omega (∑ i ∈ S, f i) w = ∑ i ∈ S, omega (f i) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [omega_zero_left]
  | insert a S ha ih => simp [Finset.sum_insert ha, omega_add_left, ih]

lemma omega_sum_right {s : ℕ} {ι : Type*} (S : Finset ι) (u : Symp s) (f : ι → Symp s) :
    omega u (∑ i ∈ S, f i) = ∑ i ∈ S, omega u (f i) := by
  rw [omega_comm, omega_sum_left]
  exact Finset.sum_congr rfl fun i _ => omega_comm _ _

/-- Product sign of a list of Pauli operators `pauliOp w.1 w.2`. -/
def wordSign {s : ℕ} : List (Symp s) → ℤ
  | [] => 1
  | w :: L => signInt (dot2 (L.map Prod.fst).sum w.2) * wordSign L

lemma wordSign_singleton {s : ℕ} (w : Symp s) : wordSign [w] = 1 := by
  simp [wordSign, dot2_zero_left]

lemma wordSign_pair {s : ℕ} (u w : Symp s) :
    wordSign [u, w] = signInt (dot2 w.1 u.2) := by
  simp [wordSign, dot2_zero_left]

lemma wordSign_append {s : ℕ} (L₁ L₂ : List (Symp s)) :
    wordSign (L₁ ++ L₂) =
      signInt (dot2 (L₂.map Prod.fst).sum (L₁.map Prod.snd).sum) * wordSign L₁ * wordSign L₂ := by
  induction L₁ with
  | nil => simp [wordSign, dot2_zero_right]
  | cons w L ih =>
      simp only [List.cons_append, wordSign, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, dot2_add_left, dot2_add_right, signInt_add, ih]
      ring

lemma wordSign_abs_one {s : ℕ} (L : List (Symp s)) : wordSign L = 1 ∨ wordSign L = -1 := by
  induction L with
  | nil => left; rfl
  | cons w L ih =>
      simp only [wordSign]
      rcases signInt_abs_one (dot2 (L.map Prod.fst).sum w.2) with h1 | h1 <;>
        rcases ih with h2 | h2 <;> simp [h1, h2]

lemma list_pauliOp_prod {s : ℕ} (L : List (Symp s)) :
    (L.map fun w => pauliOp w.1 w.2).prod =
      (wordSign L : ℚ) • pauliOp (L.map Prod.fst).sum (L.map Prod.snd).sum := by
  induction L with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, wordSign, Int.cast_one, one_smul]
      ext x y
      by_cases h : x = y
      · subst h; simp [pauliOp, dot2_zero_left]
      · simp [pauliOp, h, Ne.symm h]
  | cons w L ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, wordSign, Int.cast_mul,
        signInt_cast_rat]
      rw [ih, Matrix.mul_smul, pauliOp_mul, smul_smul, mul_comm]

/-- Coefficient extraction for `((∑ i, var i • W i) ^ k).trace` in `SubsetAlg M ℚ`. -/
lemma matrix_linear_pow_coeff {M : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (W : Fin M → Matrix α α ℚ) :
    ∀ (k : ℕ) (x y : α) (S : Finset (Fin M)),
      (((Matrix.of fun x y => ∑ i : Fin M, W i x y • SubsetAlg.var i :
          Matrix α α (SubsetAlg M ℚ)) ^ k) x y).coeff S =
        if S.card = k then
          ∑ π : Fin k ≃ {i // i ∈ S},
            (((List.finRange k).map fun r => W (π r).1).prod) x y
        else 0
  | 0, x, y, S => by
      by_cases hS : S.card = 0
      · have hSe : S = ∅ := Finset.card_eq_zero.mp hS
        subst hSe
        rw [if_pos hS]
        by_cases hxy : x = y
        · subst hxy
          have : Unique (Fin 0 ≃ { i : Fin M // False }) :=
            ⟨⟨Equiv.equivOfIsEmpty _ _⟩, fun _ => Equiv.ext fun r => Fin.elim0 r⟩
          simp
        · simp [hxy]
      · have hne : S ≠ ∅ := fun h => hS (by simp [h])
        rw [if_neg hS]
        by_cases hxy : x = y
        · subst hxy; simp [hne]
        · simp [hxy]
  | k + 1, x, y, S => by
      let Wmat : Matrix α α (SubsetAlg M ℚ) :=
        Matrix.of fun a b => ∑ i : Fin M, W i a b • SubsetAlg.var i
      change ((Wmat ^ (k + 1)) x y).coeff S = _
      rw [pow_succ', Matrix.mul_apply, SubsetAlg.coeff_sum]
      have hterm : ∀ z : α,
          (Wmat x z * (Wmat ^ k) z y).coeff S =
            ∑ i ∈ S, W i x z * ((Wmat ^ k) z y).coeff (S.erase i) := by
        intro z
        rw [SubsetAlg.mul_coeff]
        rw [← Finset.sum_subset (s₁ := S.image (fun i => ({i} : Finset (Fin M))))]
        · rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hW : (Wmat x z).coeff {i} = W i x z := by
            simp only [Wmat, Matrix.of_apply, SubsetAlg.coeff_sum, SubsetAlg.smul_coeff,
              SubsetAlg.var_coeff]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Finset.singleton_injective.ne hji.symm]
            · intro h; exact (h (Finset.mem_univ i)).elim
          rw [hW, Finset.sdiff_singleton_eq_erase]
        · intro T hT
          rcases Finset.mem_image.mp hT with ⟨i, hi, rfl⟩
          exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi)
        · intro T hT hnot
          have h0 : (Wmat x z).coeff T = 0 := by
            simp only [Wmat, Matrix.of_apply, SubsetAlg.coeff_sum, SubsetAlg.smul_coeff,
              SubsetAlg.var_coeff]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : T ≠ {i} := by
              intro h; subst h
              have hiS : i ∈ S := Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hT)
              exact hnot (Finset.mem_image.mpr ⟨i, hiS, rfl⟩)
            simp [hne]
          rw [h0, zero_mul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      by_cases hS : S.card = k + 1
      · rw [if_pos hS]
        have hScard : ∀ i ∈ S, (S.erase i).card = k := fun i hi => by
          rw [Finset.card_erase_of_mem hi, hS]; omega
        have hstep : ∑ i ∈ S, ∑ z : α, W i x z * ((Wmat ^ k) z y).coeff (S.erase i) =
            ∑ i : {i // i ∈ S}, ∑ π' : Fin k ≃ {j // j ∈ S.erase i.1},
              (W i.1 * ((List.finRange k).map fun r => W (π' r).1).prod) x y := by
          rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hIH : ∀ z : α, ((Wmat ^ k) z y).coeff (S.erase i.1) =
              ∑ π' : Fin k ≃ {j // j ∈ S.erase i.1},
                (((List.finRange k).map fun r => W (π' r).1).prod) z y := fun z => by
            rw [matrix_linear_pow_coeff W k z y (S.erase i.1), if_pos (hScard i.1 i.2)]
          simp_rw [hIH, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun π' _ => ?_
          simp [Matrix.mul_apply]
        rw [hstep]
        rw [← Fintype.sum_sigma (f := fun p : Σ i : {i // i ∈ S}, Fin k ≃ {j // j ∈ S.erase i.1} =>
          (W p.1.1 * ((List.finRange k).map fun r => W (p.2 r).1).prod) x y)]
        -- Biject `(i, π')` with `π : Fin (k + 1) ≃ {j // j ∈ S}` via `π 0 = i`.
        let e₁ : Option (Fin k) ≃ Fin (k + 1) :=
          { toFun := fun o => o.elim 0 Fin.succ
            invFun := Fin.cases none some
            left_inv := fun o => by cases o <;> simp
            right_inv := fun r => by refine Fin.cases ?_ ?_ r <;> simp }
        let e₂ (i : {i // i ∈ S}) : Option {j // j ∈ S.erase i.1} ≃ {j // j ∈ S} :=
          { toFun := fun o => o.elim i (fun j => ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
            invFun := fun j => if h : j.1 = i.1 then none else
              some ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some j =>
                  have hne : j.1 ≠ i.1 := (Finset.mem_erase.mp j.2).1
                  simp [hne]
            right_inv := fun j => by
              by_cases h : j.1 = i.1
              · ext; simp [h]
              · ext; simp [h] }
        refine Finset.sum_bij
          (fun p _ => e₁.symm.trans ((Equiv.optionCongr p.2).trans (e₂ p.1)))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ _ p₂ _ heq
          have hi : p₁.1 = p₂.1 := by
            have := congr_arg (fun f => f 0) heq
            simpa [e₁, e₂] using this
          cases p₁ with | mk i₁ π₁ =>
          cases p₂ with | mk i₂ π₂ =>
          dsimp at hi; subst hi
          refine Sigma.ext rfl (heq_of_eq ?_)
          ext r
          have := congr_arg (fun f => (f r.succ).1) heq
          have hpeq : π₁ r = π₂ r := by simpa [e₁, e₂] using this
          exact congr_arg (fun y : {j // j ∈ S.erase i₁.1} => y.1.1) hpeq
        · intro π _
          let i : {i // i ∈ S} := π 0
          let π' : Fin k ≃ {j // j ∈ S.erase i.1} :=
            { toFun := fun r => ⟨(π r.succ).1, Finset.mem_erase.mpr ⟨by
                intro h
                exact Fin.succ_ne_zero r (π.injective (Subtype.ext h)), (π r.succ).2⟩⟩
              invFun := fun j =>
                (π.symm ⟨j.1, Finset.mem_of_mem_erase j.2⟩).pred (by
                  intro h
                  have : (⟨j.1, Finset.mem_of_mem_erase j.2⟩ : {j // j ∈ S}) = i := by
                    simpa [i] using congr_arg π h
                  exact (Finset.mem_erase.mp j.2).1 (congr_arg Subtype.val this))
              left_inv := fun r => by simp
              right_inv := fun j => by
                ext
                have hne : π.symm ⟨j.1, Finset.mem_of_mem_erase j.2⟩ ≠ 0 := by
                  intro h
                  have : (⟨j.1, Finset.mem_of_mem_erase j.2⟩ : {j // j ∈ S}) = i := by
                    simpa [i] using congr_arg π h
                  exact (Finset.mem_erase.mp j.2).1 (congr_arg Subtype.val this)
                simp [Fin.succ_pred _ hne] }
          refine ⟨⟨i, π'⟩, Finset.mem_univ _, ?_⟩
          ext r
          refine Fin.cases ?_ ?_ r
          · simp [e₁, e₂, i]
          · intro r'; simp [e₁, e₂, π']
        · intro p _
          rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
          refine congr_fun (congr_fun (congr_arg₂ (· * ·) ?_ ?_) x) y
          · simp [e₁, e₂]
          · congr 1
      · rw [if_neg hS]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : (S.erase i).card ≠ k := by
          rw [Finset.card_erase_of_mem hi]
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
          omega
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [matrix_linear_pow_coeff W k z y (S.erase i), if_neg hne, mul_zero]

/-- Valuation domination in `SubsetAlg M ℚ`:
if `L.coeff ∅ = 0`, every proper nonempty `S` has `2^{|S|} ∣ L.coeff S` in `ℤ`, and
`L.coeff Finset.univ = 2^{M-1} * z_odd` with `z_odd` odd, then `(sexp L).coeff Finset.univ ≠ 0`. -/
theorem sexp_coeff_univ_ne_zero_of_v2_domination {M : ℕ} (hM : 1 ≤ M)
    (L : SubsetAlg M ℚ) (hL0 : L.coeff ∅ = 0)
    (hproper : ∀ S : Finset (Fin M), S ≠ ∅ → S ≠ Finset.univ →
      ∃ z : ℤ, L.coeff S = ((2 : ℤ) ^ S.card * z : ℚ))
    (hfull : ∃ z : ℤ, L.coeff Finset.univ = ((2 : ℤ) ^ (M - 1) * z : ℚ) ∧ z % 2 = 1) :
    (SubsetAlg.sexp L).coeff Finset.univ ≠ 0 := by
  -- Helper: for any `k ≥ 2`, `((k!⁻¹) • L^k).coeff Finset.univ` is an integer multiple of `2^M`.
  -- Prove by expressing `(L^k).coeff S` as a sum over ordered `k`-tuples of disjoint nonempty
  -- subsets summing to `S`, then grouping by the underlying unordered `k`-element set of blocks!
  have hpow_div : ∀ (k : ℕ), 2 ≤ k → k ≤ M →
      ∃ z : ℤ, (((k.factorial : ℚ)⁻¹) • L ^ k).coeff Finset.univ = ((2 : ℤ) ^ M * z : ℚ) := by
    intro k hk _
    -- Let `OrdPart k S` be functions `f : Fin k → Finset (Fin M)` whose images are nonempty,
    -- pairwise disjoint, and have `biUnion = S`.
    let OrdPart (m : ℕ) (S : Finset (Fin M)) : Finset (Fin m → Finset (Fin M)) :=
      Finset.univ.filter fun f =>
        (∀ r, (f r).Nonempty) ∧
        (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (f r₁) (f r₂)) ∧
        Finset.univ.biUnion f = S
    have hpow_eq : ∀ (m : ℕ) (S : Finset (Fin M)),
        (L ^ m).coeff S = ∑ f ∈ OrdPart m S, ∏ r : Fin m, L.coeff (f r) := by
      intro m
      induction m with
      | zero =>
          intro S
          by_cases hS : S = ∅
          · subst hS
            simp only [pow_zero, SubsetAlg.one_coeff, ↓reduceIte, OrdPart]
            rw [Finset.sum_eq_single Fin.elim0]
            · simp
            · intro f _ hf; exact (hf (funext fun r => Fin.elim0 r)).elim
            · intro h; exfalso; apply h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r, by simp⟩
          · simp only [pow_zero, SubsetAlg.one_coeff, if_neg hS, OrdPart]
            symm
            refine Finset.sum_eq_zero fun f hf => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
            exact (hS (by simpa using hf.2.2.symm)).elim
      | succ m ih =>
          intro S
          rw [pow_succ', SubsetAlg.mul_coeff]
          simp_rw [ih]
          -- Drop `T = ∅` since `L.coeff ∅ = 0`.
          have hdrop :
              ∑ T ∈ S.powerset, L.coeff T * ∑ g ∈ OrdPart m (S \ T), ∏ r : Fin m, L.coeff (g r) =
              ∑ T ∈ S.powerset.filter Finset.Nonempty,
                L.coeff T * ∑ g ∈ OrdPart m (S \ T), ∏ r : Fin m, L.coeff (g r) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun T _ hnot => ?_
            simp only [Finset.mem_filter, not_and, Finset.not_nonempty_iff_eq_empty] at hnot
            have hT0 : T = ∅ := hnot (by assumption)
            rw [hT0, hL0, zero_mul]
          rw [hdrop]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_sigma']
          symm
          refine Finset.sum_bij (fun f _ => ⟨f 0, fun r => f r.succ⟩) ?_ ?_ ?_ ?_
          · intro f hf
            simp only [OrdPart, Finset.mem_filter, Finset.mem_univ, true_and] at hf
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, OrdPart,
              Finset.mem_univ, true_and]
            have hsub : f 0 ⊆ S := by
              rw [← hf.2.2]
              exact Finset.subset_biUnion_of_mem f (Finset.mem_univ 0)
            refine ⟨⟨hsub, hf.1 0⟩, fun r => hf.1 r.succ,
              fun r₁ r₂ hne => hf.2.1 r₁.succ r₂.succ ((Fin.succ_injective _).ne hne), ?_⟩
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, ← hf.2.2]
            constructor
            · rintro ⟨r, hr⟩
              refine ⟨⟨r.succ, hr⟩, fun h0 => ?_⟩
              exact Finset.disjoint_left.mp (hf.2.1 0 r.succ (Fin.succ_ne_zero r).symm) h0 hr
            · rintro ⟨⟨r, hr⟩, h0⟩
              refine Fin.cases ?_ ?_ r hr
              · intro h; exact (h0 h).elim
              · intro r' hr'; exact ⟨r', hr'⟩
          · intro f₁ _ f₂ _ heq
            have h0 : f₁ 0 = f₂ 0 := (Sigma.mk.inj_iff.mp heq).1
            have htail : (fun r : Fin m => f₁ r.succ) = (fun r : Fin m => f₂ r.succ) :=
              eq_of_heq (Sigma.mk.inj_iff.mp heq).2
            funext r
            refine Fin.cases h0 (fun r' => congr_fun htail r') r
          · intro p hp
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, OrdPart,
              Finset.mem_univ, true_and] at hp
            let f : Fin (m + 1) → Finset (Fin M) := Fin.cons p.1 p.2
            refine ⟨f, ?_, ?_⟩
            · simp only [OrdPart, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨?_, ?_, ?_⟩
              · intro r; refine Fin.cases hp.1.2 (fun r' => hp.2.1 r') r
              · intro r₁ r₂ hne
                refine Fin.cases ?_ ?_ r₁ hne
                · intro hne
                  refine Fin.cases ?_ ?_ r₂ hne
                  · intro h0; exact (h0 rfl).elim
                  · intro r₂' _
                    have hsub : p.2 r₂' ⊆ S \ p.1 := by
                      rw [← hp.2.2.2]
                      exact Finset.subset_biUnion_of_mem p.2 (Finset.mem_univ r₂')
                    exact Disjoint.mono_right hsub disjoint_sdiff_self_right
                · intro r₁' hne
                  refine Fin.cases ?_ ?_ r₂ hne
                  · intro _
                    have hsub : p.2 r₁' ⊆ S \ p.1 := by
                      rw [← hp.2.2.2]
                      exact Finset.subset_biUnion_of_mem p.2 (Finset.mem_univ r₁')
                    exact (Disjoint.mono_right hsub disjoint_sdiff_self_right).symm
                  · intro r₂' hne'
                    exact hp.2.2.1 r₁' r₂' (fun h => hne' (congr_arg Fin.succ h))
              · ext x
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨r, hr⟩
                  refine Fin.cases ?_ ?_ r hr
                  · intro h; exact hp.1.1 h
                  · intro r' h
                    have hx : x ∈ S \ p.1 := by
                      rw [← hp.2.2.2]
                      exact Finset.mem_biUnion.mpr ⟨r', Finset.mem_univ r', h⟩
                    exact (Finset.mem_sdiff.mp hx).1
                · intro hx
                  by_cases hxp : x ∈ p.1
                  · exact ⟨0, hxp⟩
                  · have hxs : x ∈ S \ p.1 := Finset.mem_sdiff.mpr ⟨hx, hxp⟩
                    rw [← hp.2.2.2] at hxs
                    rcases Finset.mem_biUnion.mp hxs with ⟨r', _, hr'⟩
                    exact ⟨r'.succ, hr'⟩
            · exact Sigma.ext rfl (heq_of_eq (funext fun r => by simp [f]))
          · intro f _
            rw [Fin.prod_univ_succ]
    -- Group `OrdPart k Finset.univ` by the underlying unordered set of blocks `P = Finset.univ.image f`.
    let UnordPart : Finset (Finset (Finset (Fin M))) :=
      Finset.univ.filter fun P =>
        P.card = k ∧ (∀ T ∈ P, T.Nonempty) ∧
        (∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint T₁ T₂) ∧
        P.biUnion id = Finset.univ
    have hmem_unord : ∀ f ∈ OrdPart k Finset.univ, Finset.univ.image f ∈ UnordPart := by
      intro f hf
      simp only [OrdPart, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hinj : Function.Injective f := by
        intro r₁ r₂ heq
        by_contra hne
        have hdisj := hf.2.1 r₁ r₂ hne
        rw [heq, disjoint_self, Finset.bot_eq_empty] at hdisj
        exact (Finset.nonempty_iff_ne_empty.mp (hf.1 r₂)) hdisj
      simp only [UnordPart, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      · intro T hT
        rcases Finset.mem_image.mp hT with ⟨r, _, rfl⟩
        exact hf.1 r
      · intro T₁ hT₁ T₂ hT₂ hne
        rcases Finset.mem_image.mp hT₁ with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hT₂ with ⟨r₂, _, rfl⟩
        exact hf.2.1 r₁ r₂ (fun h => hne (congr_arg f h))
      · ext x
        simp only [Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_univ, true_and,
          ← hf.2.2]
        constructor
        · rintro ⟨_, ⟨r, rfl⟩, hx⟩; exact ⟨r, hx⟩
        · rintro ⟨r, hx⟩; exact ⟨f r, ⟨r, rfl⟩, hx⟩
    have hgroup :
        (L ^ k).coeff Finset.univ =
          (k.factorial : ℚ) * ∑ P ∈ UnordPart, ∏ T ∈ P, L.coeff T := by
      rw [hpow_eq k Finset.univ]
      rw [← Finset.sum_fiberwise_of_maps_to hmem_unord]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hP => ?_
      simp only [UnordPart, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      have hterm_eq : ∀ f ∈ (OrdPart k Finset.univ).filter (fun f => Finset.univ.image f = P),
          ∏ r : Fin k, L.coeff (f r) = ∏ T ∈ P, L.coeff T := by
        intro f hf
        have hfO := (Finset.mem_filter.mp hf).1
        have hfP := (Finset.mem_filter.mp hf).2
        simp only [OrdPart, Finset.mem_filter, Finset.mem_univ, true_and] at hfO
        have hinj : Function.Injective f := by
          intro r₁ r₂ heq
          by_contra hne
          have hdisj := hfO.2.1 r₁ r₂ hne
          rw [heq, disjoint_self, Finset.bot_eq_empty] at hdisj
          exact (Finset.nonempty_iff_ne_empty.mp (hfO.1 r₂)) hdisj
        rw [← hfP, Finset.prod_image (fun a _ b _ h => hinj h)]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
      congr 1
      -- Fiber cardinality = `|Fin k ≃ {T // T ∈ P}| = k!`!
      have hcard_fib :
          ((OrdPart k Finset.univ).filter (fun f => Finset.univ.image f = P)).card =
            Fintype.card (Fin k ≃ {T // T ∈ P}) := by
        symm
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun e _ r => (e r).1) ?_ ?_ ?_
        · intro e _
          rw [Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · simp only [OrdPart, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun r => hP.2.1 _ (e r).2,
              fun r₁ r₂ hne => hP.2.2.1 _ (e r₁).2 _ (e r₂).2
                (fun h => hne (e.injective (Subtype.ext h))), ?_⟩
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ← hP.2.2.2, id_eq]
            constructor
            · rintro ⟨r, hx⟩; exact ⟨(e r).1, (e r).2, hx⟩
            · rintro ⟨T, hTP, hx⟩
              refine ⟨e.symm ⟨T, hTP⟩, ?_⟩
              simpa using hx
          · ext T
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨r, rfl⟩; exact (e r).2
            · intro hTP; exact ⟨e.symm ⟨T, hTP⟩, by simp⟩
        · intro e₁ _ e₂ _ heq
          apply Equiv.ext
          intro r
          exact Subtype.ext (congr_fun heq r)
        · intro f hf
          have hfO := (Finset.mem_filter.mp hf).1
          have hfP := (Finset.mem_filter.mp hf).2
          simp only [OrdPart, Finset.mem_filter, Finset.mem_univ, true_and] at hfO
          have hinj : Function.Injective f := by
            intro r₁ r₂ heq
            by_contra hne
            have hdisj := hfO.2.1 r₁ r₂ hne
            rw [heq, disjoint_self, Finset.bot_eq_empty] at hdisj
            exact (Finset.nonempty_iff_ne_empty.mp (hfO.1 r₂)) hdisj
          have hmem : ∀ r, f r ∈ P := fun r => by
            rw [← hfP]; exact Finset.mem_image_of_mem f (Finset.mem_univ r)
          let g : Fin k → {T // T ∈ P} := fun r => ⟨f r, hmem r⟩
          have hg_inj : Function.Injective g := fun r₁ r₂ h => hinj (congr_arg Subtype.val h)
          have hcard_eq : Fintype.card (Fin k) = Fintype.card {T // T ∈ P} := by
            rw [Fintype.card_fin, Fintype.card_coe, hP.1]
          let e : Fin k ≃ {T // T ∈ P} := Equiv.ofBijective g
            ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩)
          exact ⟨e, Finset.mem_univ _, funext fun r => rfl⟩
      have hcard_eq : Fintype.card (Fin k ≃ {T // T ∈ P}) = k.factorial := by
        have hPcard : Fintype.card {T // T ∈ P} = k := by rw [Fintype.card_coe, hP.1]
        let e0 : {T // T ∈ P} ≃ Fin k := Fintype.equivFinOfCardEq hPcard
        calc Fintype.card (Fin k ≃ {T // T ∈ P})
            = Fintype.card (Fin k ≃ Fin k) := Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e0)
          _ = k.factorial := by simp [Fintype.card_perm]
      rw [hcard_fib, hcard_eq]
    have hcoeff : (((k.factorial : ℚ)⁻¹) • L ^ k).coeff Finset.univ =
        ∑ P ∈ UnordPart, ∏ T ∈ P, L.coeff T := by
      rw [SubsetAlg.smul_coeff, hgroup, ← mul_assoc]
      have hne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [inv_mul_cancel₀ hne, one_mul]
    -- Every `P ∈ UnordPart` has all blocks proper and nonempty, with cards summing to `M`.
    have hterm_div : ∀ P ∈ UnordPart,
        ∃ z : ℤ, ∏ T ∈ P, L.coeff T = ((2 : ℤ) ^ M * z : ℚ) := by
      intro P hP
      simp only [UnordPart, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      have hproper_P : ∀ T ∈ P, ∃ z : ℤ, L.coeff T = ((2 : ℤ) ^ T.card * z : ℚ) := by
        intro T hT
        have hTne : T ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (hP.2.1 T hT)
        have hTnu : T ≠ Finset.univ := by
          intro hTu
          have hlt : 1 < P.card := by omega
          rcases Finset.one_lt_card.mp hlt with ⟨T₁, h1, T₂, h2, h12⟩
          obtain ⟨T', hT'P, hT'ne⟩ : ∃ T' ∈ P, T' ≠ T := by
            by_cases hT1 : T₁ = T
            · exact ⟨T₂, h2, fun h => h12 (hT1.trans h.symm)⟩
            · exact ⟨T₁, h1, hT1⟩
          have hdisj := hP.2.2.1 T hT T' hT'P hT'ne.symm
          obtain ⟨x, hx⟩ := hP.2.1 T' hT'P
          exact Finset.disjoint_left.mp hdisj (hTu.symm ▸ Finset.mem_univ x) hx
        exact hproper T hTne hTnu
      choose z hz using hproper_P
      have hprod : ∏ T ∈ P, L.coeff T =
          ((2 : ℤ) ^ (∑ T ∈ P, T.card) * ∏ T ∈ P.attach, z T.1 T.2 : ℚ) := by
        rw [← Finset.prod_attach P]
        have h1 : ∏ T ∈ P.attach, L.coeff T.1 =
            ∏ T ∈ P.attach, (((2 : ℤ) ^ T.1.card : ℚ) * (z T.1 T.2 : ℚ)) :=
          Finset.prod_congr rfl fun T _ => by simpa [Int.cast_mul, Int.cast_pow] using hz T.1 T.2
        rw [h1, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
        push_cast
        congr 1
        rw [Finset.prod_attach P (fun T => (2 : ℚ) ^ T.card), Finset.prod_pow_eq_pow_sum]
      have hsum_card : ∑ T ∈ P, T.card = M := by
        have hbi : (P.biUnion id).card = ∑ T ∈ P, T.card :=
          Finset.card_biUnion fun T₁ hT₁ T₂ hT₂ hne => hP.2.2.1 T₁ hT₁ T₂ hT₂ hne
        rw [← hbi, hP.2.2.2, Finset.card_univ, Fintype.card_fin]
      rw [hprod, hsum_card]
      exact ⟨∏ T ∈ P.attach, z T.1 T.2, rfl⟩
    choose zP hzP using hterm_div
    refine ⟨∑ P ∈ UnordPart.attach, zP P.1 P.2, ?_⟩
    rw [hcoeff, ← Finset.sum_attach UnordPart]
    have hsum : ∑ P ∈ UnordPart.attach, ∏ T ∈ P.1, L.coeff T =
        ∑ P ∈ UnordPart.attach, (((2 : ℤ) ^ M : ℚ) * (zP P.1 P.2 : ℚ)) :=
      Finset.sum_congr rfl fun P _ => by simpa [Int.cast_mul, Int.cast_pow] using hzP P.1 P.2
    rw [hsum, ← Finset.mul_sum]
    push_cast
    rfl
  -- Sum `sexp L = ∑ k ∈ range (M + 1), (k!⁻¹) • L^k`:
  -- `k = 0` gives `0`, `k = 1` gives `L.coeff univ = 2^(M-1) * z_odd`, `k ≥ 2` gives `2^M * z_rest`.
  rcases hfull with ⟨z_odd, hz_odd, hodd⟩
  have hsum_ge2 : ∃ z_rest : ℤ,
      ∑ k ∈ (Finset.range (M + 1)).filter (fun k => 2 ≤ k),
        (((k.factorial : ℚ)⁻¹) • L ^ k).coeff Finset.univ = ((2 : ℤ) ^ M * z_rest : ℚ) := by
    have hmem : ∀ k ∈ (Finset.range (M + 1)).filter (fun k => 2 ≤ k),
        ∃ z : ℤ, (((k.factorial : ℚ)⁻¹) • L ^ k).coeff Finset.univ = ((2 : ℤ) ^ M * z : ℚ) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact hpow_div k hk.2 (by omega)
    choose zk hzk using hmem
    refine ⟨∑ k ∈ ((Finset.range (M + 1)).filter (fun k => 2 ≤ k)).attach, zk k.1 k.2, ?_⟩
    rw [← Finset.sum_attach]
    have h1 : ∑ k ∈ ((Finset.range (M + 1)).filter (fun k => 2 ≤ k)).attach,
          (((k.1.factorial : ℚ)⁻¹) • L ^ k.1).coeff Finset.univ =
        ∑ k ∈ ((Finset.range (M + 1)).filter (fun k => 2 ≤ k)).attach,
          (((2 : ℤ) ^ M : ℚ) * (zk k.1 k.2 : ℚ)) :=
      Finset.sum_congr rfl fun k _ => by simpa [Int.cast_mul, Int.cast_pow] using hzk k.1 k.2
    rw [h1, ← Finset.mul_sum]
    push_cast
    rfl
  rcases hsum_ge2 with ⟨z_rest, hz_rest⟩
  have hsplit : (SubsetAlg.sexp L).coeff Finset.univ =
      L.coeff Finset.univ +
      ∑ k ∈ (Finset.range (M + 1)).filter (fun k => 2 ≤ k),
        (((k.factorial : ℚ)⁻¹) • L ^ k).coeff Finset.univ := by
    rw [SubsetAlg.sexp, SubsetAlg.coeff_sum]
    have h0 : (((0 : ℕ).factorial : ℚ)⁻¹ • L ^ 0).coeff Finset.univ = 0 := by
      have hne : (Finset.univ : Finset (Fin M)) ≠ ∅ := by
        intro h
        have := congr_arg Finset.card h
        simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty] at this
        omega
      simp [hne]
    have h1 : (((1 : ℕ).factorial : ℚ)⁻¹ • L ^ 1).coeff Finset.univ = L.coeff Finset.univ := by
      simp
    have hpart : Finset.range (M + 1) =
        insert 0 (insert 1 ((Finset.range (M + 1)).filter (fun k => 2 ≤ k))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]
      omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), h0, h1, zero_add]
  rw [hsplit, hz_odd, hz_rest]
  have hpowM : ((2 : ℤ) ^ M : ℚ) = ((2 : ℤ) ^ (M - 1) : ℚ) * 2 := by
    have hMeq : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hMeq]
    push_cast
    rw [pow_succ]
  rw [hpowM]
  have hfactor : (((2 : ℤ) ^ (M - 1) : ℚ) * (z_odd : ℚ)) +
      (((2 : ℤ) ^ (M - 1) : ℚ) * 2 * (z_rest : ℚ)) =
      ((2 : ℤ) ^ (M - 1) : ℚ) * ((z_odd + 2 * z_rest : ℤ) : ℚ) := by
    push_cast; ring
  rw [hfactor]
  apply mul_ne_zero
  · positivity
  · exact_mod_cast (show z_odd + 2 * z_rest ≠ 0 by omega)

end BGS
