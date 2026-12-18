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
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

namespace BGS

/-- Vector space `(ZMod 2)^n`. -/
abbrev Vec2 (n : ℕ) := Fin n → ZMod 2

/-- Standard basis vector `e_k` in `Vec2 n`. -/
def stdBasis {n : ℕ} (k : Fin n) : Vec2 n :=
  fun j => if j = k then 1 else 0

/-- Standard dot product over `ZMod 2`. -/
def dot2 {n : ℕ} (x y : Vec2 n) : ZMod 2 :=
  ∑ j : Fin n, x j * y j

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · exact (ha rfl).elim
  · rfl

lemma even_card_filter_eq_one_iff_sum_eq_zero {ι : Type*} [Fintype ι]
    (f : ι → ZMod 2) :
    Even (Finset.univ.filter (fun i => f i = 1)).card ↔ ∑ i : ι, f i = 0 := by
  have hsum : ∑ i : ι, f i = ((Finset.univ.filter (fun i => f i = 1)).card : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases zmod2_eq_zero_or_one (f i) with h | h <;> simp [h]
  rw [hsum, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- Coordinate swap linear equivalence on `Vec2 n`. -/
def swapCoordEquiv {n : ℕ} (a b : Fin n) : Vec2 n ≃ₗ[ZMod 2] Vec2 n where
  toFun x j := x (Equiv.swap a b j)
  invFun x j := x (Equiv.swap a b j)
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  map_add' x y := by ext j; rfl
  map_smul' c x := by ext j; rfl

/-- Elementary transvection adding coordinate `b` into coordinate `a` (for `a ≠ b`).
Over `ZMod 2` this map is its own inverse. -/
def addCoordEquiv {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Vec2 n ≃ₗ[ZMod 2] Vec2 n where
  toFun x j := if j = a then x a + x b else x j
  invFun x j := if j = a then x a + x b else x j
  left_inv x := by
    ext j
    by_cases h : j = a
    · subst h
      simp [hab.symm, add_assoc, zmod2_add_self]
    · simp [h]
  right_inv x := by
    ext j
    by_cases h : j = a
    · subst h
      simp [hab.symm, add_assoc, zmod2_add_self]
    · simp [h]
  map_add' x y := by
    ext j
    by_cases h : j = a
    · simp [h]; ring
    · simp [h]
  map_smul' c x := by
    ext j
    by_cases h : j = a
    · simp [h]; ring
    · simp [h]

/-- Lift a linear equivalence on `Vec2 n` to `Vec2 (n + 1)`, fixing the last coordinate. -/
def liftInitEquiv {n : ℕ} (e : Vec2 n ≃ₗ[ZMod 2] Vec2 n) :
    Vec2 (n + 1) ≃ₗ[ZMod 2] Vec2 (n + 1) where
  toFun x := Fin.snoc (e (Fin.init x)) (x (Fin.last n))
  invFun x := Fin.snoc (e.symm (Fin.init x)) (x (Fin.last n))
  left_inv x := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      simp [Fin.snoc_castSucc, Fin.init_def]
  right_inv x := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      simp [Fin.snoc_castSucc, Fin.init_def]
  map_add' x y := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      have hinit : Fin.init (x + y) = Fin.init x + Fin.init y := by
        ext k; rfl
      simp [Fin.snoc_castSucc, hinit, map_add]
  map_smul' c x := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      have hinit : Fin.init (c • x) = c • Fin.init x := by
        ext k; rfl
      simp [Fin.snoc_castSucc, hinit, map_smul]

/-- For any vector `w` in `Vec2 (n + 2)`, there is a linear equivalence `ψ` whose last
coordinate kills `w`. -/
lemma exists_equiv_last_eq_zero {n : ℕ} (w : Vec2 (n + 2)) :
    ∃ ψ : Vec2 (n + 2) ≃ₗ[ZMod 2] Vec2 (n + 2), ψ w (Fin.last (n + 1)) = 0 := by
  by_cases hw : w = 0
  · exact ⟨LinearEquiv.refl _ _, by simp [hw]⟩
  · have hne : ∃ j : Fin (n + 2), w j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    rcases hne with ⟨j₀, hj₀⟩
    have hj₀1 : w j₀ = 1 := zmod2_eq_one_of_ne_zero hj₀
    have hcard : 1 < Fintype.card (Fin (n + 2)) := by simp
    rcases Fintype.exists_ne_of_one_lt_card hcard j₀ with ⟨j₁, hj₁⟩
    rcases zmod2_eq_zero_or_one (w j₁) with hw1 | hw1
    · refine ⟨swapCoordEquiv j₁ (Fin.last (n + 1)), ?_⟩
      simp [swapCoordEquiv, hw1]
    · refine ⟨(addCoordEquiv j₀ j₁ hj₁.symm).trans (swapCoordEquiv j₀ (Fin.last (n + 1))), ?_⟩
      simp [swapCoordEquiv, addCoordEquiv, hj₀1, hw1, zmod2_add_self]

/-- Predicate that `k` is the highest nonzero coordinate of `x`. -/
def IsTopBit {n : ℕ} (x : Vec2 n) (k : Fin n) : Prop :=
  x k = 1 ∧ ∀ j : Fin n, k < j → x j = 0

instance {n : ℕ} (x : Vec2 n) (k : Fin n) : Decidable (IsTopBit x k) := by
  unfold IsTopBit; infer_instance

/-- Every nonzero vector in `Vec2 n` has a unique top bit. -/
lemma exists_unique_isTopBit {n : ℕ} {x : Vec2 n} (hx : x ≠ 0) :
    ∃! k : Fin n, IsTopBit x k := by
  have hne : (Finset.univ.filter (fun j : Fin n => x j ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx
    ext j
    have : j ∉ Finset.univ.filter (fun j : Fin n => x j ≠ 0) := by simp [h]
    simpa using this
  let k := (Finset.univ.filter (fun j : Fin n => x j ≠ 0)).max' hne
  have hk_mem : k ∈ Finset.univ.filter (fun j : Fin n => x j ≠ 0) := Finset.max'_mem _ hne
  have hk_top : IsTopBit x k := by
    refine ⟨zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hk_mem).2, fun j hkj => ?_⟩
    by_contra hj
    have hj_mem : j ∈ Finset.univ.filter (fun j : Fin n => x j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    exact not_le_of_gt hkj (Finset.le_max' _ _ hj_mem)
  refine ⟨k, hk_top, fun k' hk' => ?_⟩
  rcases lt_trichotomy k' k with hlt | rfl | hgt
  · have h0 := hk'.2 k hlt
    rw [hk_top.1] at h0
    exact absurd h0 (by decide)
  · rfl
  · have h0 := hk_top.2 k' hgt
    rw [hk'.1] at h0
    exact absurd h0 (by decide)

/-- Existence of an even flag in standard coordinates: for any even-sized family of nonzero
vectors in `Vec2 n`, there is a linear automorphism making every top-bit stratum even. -/
theorem exists_even_flag_std :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
      (_heven : Even (Fintype.card ι))
      (v : ι → Vec2 n) (_hv : ∀ i, v i ≠ 0),
      ∃ e : Vec2 n ≃ₗ[ZMod 2] Vec2 n,
        ∀ k : Fin n, Even (Finset.univ.filter (fun i => IsTopBit (e (v i)) k)).card
  | 0, _, _, _, _, _, _ => ⟨LinearEquiv.refl _ _, fun k => Fin.elim0 k⟩
  | 1, ι, _, _, heven, v, hv => by
      refine ⟨LinearEquiv.refl _ _, fun k => ?_⟩
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      have hfilt : Finset.univ.filter (fun i : ι => IsTopBit ((LinearEquiv.refl (ZMod 2) (Vec2 1)) (v i)) 0) = Finset.univ := by
        ext i
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, iff_true, LinearEquiv.refl_apply]
        refine ⟨?_, fun j hj => absurd hj (by omega)⟩
        by_contra h0
        apply hv i
        ext j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        rcases zmod2_eq_zero_or_one (v i 0) with h | h
        · exact h
        · exact (h0 h).elim
      rw [hfilt, Finset.card_univ]
      exact heven
  | n + 2, ι, _, _, heven, v, hv => by
      rcases exists_equiv_last_eq_zero (∑ i : ι, v i) with ⟨ψ, hψ⟩
      have hsum_last : ∑ i : ι, ψ (v i) (Fin.last (n + 1)) = 0 := by
        have h1 : (∑ i : ι, ψ (v i)) (Fin.last (n + 1)) = 0 := by
          rw [← map_sum, hψ]
        simpa [Finset.sum_apply] using h1
      have heven_top : Even (Finset.univ.filter (fun i : ι => ψ (v i) (Fin.last (n + 1)) = 1)).card :=
        (even_card_filter_eq_one_iff_sum_eq_zero (fun i => ψ (v i) (Fin.last (n + 1)))).mpr hsum_last
      let A := Finset.univ.filter (fun i : ι => ψ (v i) (Fin.last (n + 1)) = 0)
      have hcard_split :
          A.card + (Finset.univ.filter (fun i : ι => ψ (v i) (Fin.last (n + 1)) = 1)).card =
            Fintype.card ι := by
        have hdisj : Disjoint A (Finset.univ.filter (fun i : ι => ψ (v i) (Fin.last (n + 1)) = 1)) := by
          rw [Finset.disjoint_filter]
          intro i _ h0 h1
          rw [h0] at h1
          exact absurd h1 (by decide)
        have hunion : A ∪ Finset.univ.filter (fun i : ι => ψ (v i) (Fin.last (n + 1)) = 1) =
            Finset.univ := by
          ext i
          simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact zmod2_eq_zero_or_one _
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      have heven_A : Even (Fintype.card {i : ι // i ∈ A}) := by
        rw [Fintype.card_coe]
        rcases heven with ⟨a, ha⟩
        rcases heven_top with ⟨b, hb⟩
        have : A.card = 2 * a - 2 * b := by omega
        have hle : b ≤ a := by omega
        refine ⟨a - b, ?_⟩
        omega
      let v' : {i : ι // i ∈ A} → Vec2 (n + 1) := fun x => Fin.init (ψ (v x.1))
      have hv' : ∀ x : {i : ι // i ∈ A}, v' x ≠ 0 := by
        intro x hx
        apply hv x.1
        apply ψ.injective
        rw [map_zero]
        ext j
        refine Fin.lastCases ?_ ?_ j
        · exact (Finset.mem_filter.mp x.2).2
        · intro i
          have := congr_fun hx i
          simpa [v', Fin.init] using this
      rcases exists_even_flag_std (n + 1) heven_A v' hv' with ⟨e', he'⟩
      let e := ψ.trans (liftInitEquiv e')
      refine ⟨e, fun k => ?_⟩
      refine Fin.lastCases ?_ ?_ k
      · have hfilt :
            Finset.univ.filter (fun i : ι => IsTopBit (e (v i)) (Fin.last (n + 1))) =
            Finset.univ.filter (fun i : ι => ψ (v i) (Fin.last (n + 1)) = 1) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsTopBit, e,
            LinearEquiv.trans_apply, liftInitEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, Fin.snoc_last]
          constructor
          · exact fun h => h.1
          · exact fun h => ⟨h, fun j hj => absurd hj (not_lt_of_ge (Fin.le_last j))⟩
        rw [hfilt]
        exact heven_top
      · intro k'
        have hcard_eq :
            (Finset.univ.filter (fun i : ι => IsTopBit (e (v i)) k'.castSucc)).card =
            (Finset.univ.filter (fun x : {i : ι // i ∈ A} => IsTopBit (e' (v' x)) k')).card := by
          refine Finset.card_bij (fun i hi => ⟨i, ?_⟩) ?_ ?_ ?_
          · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            have htop := (Finset.mem_filter.mp hi).2
            have hlast := htop.2 (Fin.last (n + 1)) (Fin.castSucc_lt_last k')
            simpa [e, liftInitEquiv] using hlast
          · intro i hi
            have htop := (Finset.mem_filter.mp hi).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, fun j hj => ?_⟩
            · simpa [e, liftInitEquiv, Fin.snoc_castSucc, v'] using htop.1
            · have := htop.2 j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
              simpa [e, liftInitEquiv, Fin.snoc_castSucc, v'] using this
          · intro i₁ _ i₂ _ h
            exact congr_arg Subtype.val h
          · intro x hx
            have htop := (Finset.mem_filter.mp hx).2
            have hlast0 : ψ (v x.1) (Fin.last (n + 1)) = 0 := (Finset.mem_filter.mp x.2).2
            refine ⟨x.1, ?_, rfl⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, fun j hj => ?_⟩
            · simpa [e, liftInitEquiv, Fin.snoc_castSucc, v'] using htop.1
            · refine Fin.lastCases ?_ ?_ j hj
              · intro _
                simpa [e, liftInitEquiv] using hlast0
              · intro j' hj'
                have hjlt : k' < j' := Fin.castSucc_lt_castSucc_iff.mp hj'
                simpa [e, liftInitEquiv, Fin.snoc_castSucc, v'] using htop.2 j' hjlt
        rw [hcard_eq]
        exact he' k'

end BGS
