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
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

@[expose] public section

namespace BGS

/-- The square-free multilinear quotient algebra `R[t_0, ..., t_{M-1}] / (t_0^2, ..., t_{M-1}^2)`,
represented directly by coefficients on `Finset (Fin M)`. -/
@[ext]
structure SubsetAlg (M : ℕ) (R : Type*) where
  coeff : Finset (Fin M) → R

namespace SubsetAlg

variable {M : ℕ} {R : Type*}

section CommRing

variable [CommRing R]

instance : Zero (SubsetAlg M R) := ⟨⟨fun _ => 0⟩⟩
instance : One (SubsetAlg M R) := ⟨⟨fun S => if S = ∅ then 1 else 0⟩⟩
instance : Add (SubsetAlg M R) := ⟨fun f g => ⟨fun S => f.coeff S + g.coeff S⟩⟩
instance : Neg (SubsetAlg M R) := ⟨fun f => ⟨fun S => -f.coeff S⟩⟩
instance : Sub (SubsetAlg M R) := ⟨fun f g => ⟨fun S => f.coeff S - g.coeff S⟩⟩
instance : SMul R (SubsetAlg M R) := ⟨fun c f => ⟨fun S => c * f.coeff S⟩⟩

instance : Mul (SubsetAlg M R) :=
  ⟨fun f g => ⟨fun S => ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T)⟩⟩

@[simp] lemma zero_coeff (S : Finset (Fin M)) : (0 : SubsetAlg M R).coeff S = 0 := rfl
@[simp] lemma one_coeff (S : Finset (Fin M)) :
    (1 : SubsetAlg M R).coeff S = if S = ∅ then 1 else 0 := rfl
@[simp] lemma add_coeff (f g : SubsetAlg M R) (S : Finset (Fin M)) :
    (f + g).coeff S = f.coeff S + g.coeff S := rfl
@[simp] lemma neg_coeff (f : SubsetAlg M R) (S : Finset (Fin M)) :
    (-f).coeff S = -f.coeff S := rfl
@[simp] lemma sub_coeff (f g : SubsetAlg M R) (S : Finset (Fin M)) :
    (f - g).coeff S = f.coeff S - g.coeff S := rfl
@[simp] lemma smul_coeff (c : R) (f : SubsetAlg M R) (S : Finset (Fin M)) :
    (c • f).coeff S = c * f.coeff S := rfl
lemma mul_coeff (f g : SubsetAlg M R) (S : Finset (Fin M)) :
    (f * g).coeff S = ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T) := rfl

lemma mul_comm' (f g : SubsetAlg M R) : f * g = g * f := by
  ext S
  simp only [mul_coeff]
  refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T₁ hT₁ T₂ hT₂ h
    have h1 := Finset.mem_powerset.mp hT₁
    have h2 := Finset.mem_powerset.mp hT₂
    calc T₁ = S \ (S \ T₁) := (Finset.sdiff_sdiff_eq_self h1).symm
      _ = S \ (S \ T₂) := by rw [h]
      _ = T₂ := Finset.sdiff_sdiff_eq_self h2
  · intro T hT
    refine ⟨S \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩
  · intro T hT
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT), mul_comm]

lemma mul_assoc' (f g h : SubsetAlg M R) : f * g * h = f * (g * h) := by
  ext S
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  -- Both sides sum `f A * g B * h C` over disjoint triples `A ∪ B ∪ C = S`.
  -- Reindex LHS `(U, A)` (`A ⊆ U ⊆ S`) to `(A, B)` (`A ⊆ S`, `B = U \ A ⊆ S \ A`).
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 (le_refl _)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
    have hA : p₁.2 = p₂.2 := (Sigma.mk.inj_iff.mp heq).1
    have hB : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hU : p₁.1 = p₂.1 := by
      have h1 : p₁.2 ∪ (p₁.1 \ p₁.2) = p₁.1 := Finset.union_sdiff_of_subset hp₁.2
      have h2 : p₂.2 ∪ (p₂.1 \ p₂.2) = p₂.1 := Finset.union_sdiff_of_subset hp₂.2
      rw [← h1, ← h2, hB, hA]
    exact Sigma.ext hU (heq_of_eq hA)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
    refine ⟨⟨q.1 ∪ q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨Finset.union_subset hq.1 (hq.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · refine Sigma.ext rfl (heq_of_eq ?_)
      have hdisj : Disjoint q.1 q.2 :=
        Disjoint.mono_right hq.2 disjoint_sdiff_self_right
      exact Finset.union_sdiff_cancel_left hdisj
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    have hsdiff : (S \ p.2) \ (p.1 \ p.2) = S \ p.1 := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxS, hxp2⟩, hnot⟩
        refine ⟨hxS, fun hxp1 => hnot ⟨hxp1, hxp2⟩⟩
      · rintro ⟨hxS, hxp1⟩
        exact ⟨⟨hxS, fun h => hxp1 (hp.2 h)⟩, fun h => hxp1 h.1⟩
    rw [hsdiff, mul_assoc]

lemma one_mul' (f : SubsetAlg M R) : 1 * f = f := by
  ext S
  simp only [mul_coeff, one_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T _ hT; simp [hT]
  · intro h; exact (h (Finset.mem_powerset.mpr (Finset.empty_subset S))).elim

lemma left_distrib' (f g h : SubsetAlg M R) : f * (g + h) = f * g + f * h := by
  ext S
  simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]

instance : CommRing (SubsetAlg M R) where
  add_assoc f g h := by ext S; exact add_assoc _ _ _
  zero_add f := by ext S; exact zero_add _
  add_zero f := by ext S; exact add_zero _
  add_comm f g := by ext S; exact add_comm _ _
  neg_add_cancel f := by ext S; exact neg_add_cancel _
  sub_eq_add_neg f g := by ext S; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one f := by rw [mul_comm', one_mul']
  left_distrib := left_distrib'
  right_distrib f g h := by rw [mul_comm', left_distrib', mul_comm' f h, mul_comm' g h]
  zero_mul f := by ext S; simp [mul_coeff]
  mul_zero f := by ext S; simp [mul_coeff]
  mul_comm := mul_comm'

/-- Constant embedding `R →+* SubsetAlg M R`. -/
def C : R →+* SubsetAlg M R where
  toFun r := ⟨fun S => if S = ∅ then r else 0⟩
  map_one' := rfl
  map_mul' a b := by
    ext S
    simp only [mul_coeff]
    rw [Finset.sum_eq_single ∅]
    · by_cases hS : S = ∅ <;> simp [hS]
    · intro T _ hT; simp [hT]
    · intro h; exact (h (Finset.mem_powerset.mpr (Finset.empty_subset S))).elim
  map_zero' := by ext S; simp
  map_add' a b := by ext S; by_cases hS : S = ∅ <;> simp [hS]

@[simp] lemma C_coeff (r : R) (S : Finset (Fin M)) :
    (C r : SubsetAlg M R).coeff S = if S = ∅ then r else 0 := rfl

lemma C_mul_eq_smul (r : R) (f : SubsetAlg M R) : C r * f = r • f := by
  ext S
  simp only [mul_coeff, C_coeff, smul_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T _ hT; simp [hT]
  · intro h; exact (h (Finset.mem_powerset.mpr (Finset.empty_subset S))).elim

instance : Algebra R (SubsetAlg M R) where
  algebraMap := C
  commutes' _ _ := mul_comm _ _
  smul_def' r f := (C_mul_eq_smul r f).symm

/-- Indeterminate `t_i` in `SubsetAlg M R`. -/
def var (i : Fin M) : SubsetAlg M R :=
  ⟨fun S => if S = {i} then 1 else 0⟩

@[simp] lemma var_coeff (i : Fin M) (S : Finset (Fin M)) :
    (var i : SubsetAlg M R).coeff S = if S = {i} then 1 else 0 := rfl

lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → SubsetAlg M R) (S : Finset (Fin M)) :
    (∑ i ∈ s, f i).coeff S = ∑ i ∈ s, (f i).coeff S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] lemma coeff_empty_mul (f g : SubsetAlg M R) :
    (f * g).coeff ∅ = f.coeff ∅ * g.coeff ∅ := by
  simp [mul_coeff]

lemma coeff_empty_pow (f : SubsetAlg M R) (k : ℕ) :
    (f ^ k).coeff ∅ = (f.coeff ∅) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, coeff_empty_mul, ih, pow_succ]

/-- Ring homomorphism `evalEmpty : SubsetAlg M R →+* R` extracting the constant term. -/
def evalEmpty : SubsetAlg M R →+* R where
  toFun f := f.coeff ∅
  map_one' := by simp
  map_mul' := coeff_empty_mul
  map_zero' := by simp
  map_add' _ _ := rfl

/-- If `f` has zero constant term, then `(f ^ k).coeff S = 0` whenever `S.card < k`. -/
lemma pow_coeff_eq_zero_of_card_lt {f : SubsetAlg M R} (hf : f.coeff ∅ = 0) :
    ∀ (k : ℕ) (S : Finset (Fin M)), S.card < k → (f ^ k).coeff S = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, S, hS => by
      rw [pow_succ, mul_coeff]
      refine Finset.sum_eq_zero fun T hT => ?_
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      by_cases hTs : S \ T = ∅
      · rw [hTs, hf, mul_zero]
      · have hpos : 0 < (S \ T).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTs)
        have hcard : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
        have hTlt : T.card < k := by omega
        rw [pow_coeff_eq_zero_of_card_lt hf k T hTlt, zero_mul]

/-- Every nilpotent element (`f.coeff ∅ = 0`) satisfies `f ^ (M + 1) = 0`. -/
lemma pow_succ_eq_zero {f : SubsetAlg M R} (hf : f.coeff ∅ = 0) :
    f ^ (M + 1) = 0 := by
  ext S
  have hle : S.card ≤ M := by
    calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
      _ = M := by simp
  exact pow_coeff_eq_zero_of_card_lt hf (M + 1) S (by omega)

/-- Matrix nilpotency: if every entry of `A` has zero constant term, then `((A ^ k) x y).coeff S = 0`
whenever `S.card < k`. -/
lemma matrix_pow_coeff_eq_zero_of_card_lt {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α (SubsetAlg M R)} (hA : ∀ x y, (A x y).coeff ∅ = 0) :
    ∀ (k : ℕ) (x y : α) (S : Finset (Fin M)), S.card < k → ((A ^ k) x y).coeff S = 0
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, x, y, S, hS => by
      rw [pow_succ, Matrix.mul_apply, coeff_sum]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [mul_coeff]
      refine Finset.sum_eq_zero fun T hT => ?_
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      by_cases hTs : S \ T = ∅
      · rw [hTs, hA z y, mul_zero]
      · have hpos : 0 < (S \ T).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTs)
        have hcard : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
        have hTlt : T.card < k := by omega
        rw [matrix_pow_coeff_eq_zero_of_card_lt hA k x z T hTlt, zero_mul]

/-- Every matrix with nilpotent entries satisfies `A ^ (M + 1) = 0`. -/
lemma matrix_pow_succ_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α (SubsetAlg M R)} (hA : ∀ x y, (A x y).coeff ∅ = 0) :
    A ^ (M + 1) = 0 := by
  ext x y S
  have hle : S.card ≤ M := by
    calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
      _ = M := by simp
  exact matrix_pow_coeff_eq_zero_of_card_lt hA (M + 1) x y S (by omega)

/-- Exact coefficient of `Finset.univ` in a product of linear forms `C (j r) + ∑ i, u r i • var i`. -/
lemma prod_linear_coeff_univ (j : Fin M → R) (u : Fin M → Fin M → R) :
    (∏ r : Fin M, (C (j r) + ∑ i : Fin M, u r i • var i)).coeff Finset.univ =
      ∑ σ : Equiv.Perm (Fin M), ∏ r : Fin M, u r (σ r) := by
  -- Prove the general subset version for any `s : Finset (Fin M)`:
  -- `(∏ r ∈ s, L r).coeff S` when `s.card = S.card` is the sum over bijections `s → S`.
  have hgen : ∀ (s : Finset (Fin M)) (S : Finset (Fin M)),
      S.card = s.card →
      (∏ r ∈ s, (C (j r) + ∑ i : Fin M, u r i • var i)).coeff S =
        ∑ f : {r // r ∈ s} ≃ {i // i ∈ S}, ∏ r : {r // r ∈ s}, u r.1 (f r).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro S hS
        have hSe : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
        subst hSe
        simp
    | insert a s ha ih =>
        intro S hS
        rw [Finset.prod_insert ha, mul_coeff]
        -- Only `T = {i}` with `i ∈ S` can contribute: `T = ∅` gives `S \ ∅ = S` with card `s.card + 1 > s.card`.
        have hbig : ∀ U : Finset (Fin M), s.card < U.card →
            (∏ r ∈ s, (C (j r) + ∑ i : Fin M, u r i • var i)).coeff U = 0 := by
          clear ih hS S a ha
          induction s using Finset.induction_on with
          | empty =>
              intro U hU
              have hne : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by simpa using hU))
              simp [hne]
          | insert b s' hb ih' =>
              intro U hU
              rw [Finset.prod_insert hb, mul_coeff]
              refine Finset.sum_eq_zero fun T hT => ?_
              have hTU : T ⊆ U := Finset.mem_powerset.mp hT
              by_cases hT1 : T.card ≤ 1
              · have hcard : (U \ T).card + T.card = U.card := Finset.card_sdiff_add_card_eq_card hTU
                rw [Finset.card_insert_of_notMem hb] at hU
                rw [ih' (U \ T) (by omega), mul_zero]
              · have hzero : (C (j b) + ∑ i : Fin M, u b i • var i).coeff T = 0 := by
                  have hT0 : T ≠ ∅ := by
                    intro h; subst h; exact hT1 (by simp)
                  rw [add_coeff, C_coeff, if_neg hT0, zero_add, coeff_sum]
                  refine Finset.sum_eq_zero fun i _ => ?_
                  have hTi : T ≠ {i} := by
                    intro h; subst h; exact hT1 (by simp)
                  simp [hTi]
                rw [hzero, zero_mul]
        -- Compute LHS by splitting off `T = {i}` for `i ∈ S`.
        have hlhs : ∑ T ∈ S.powerset,
              (C (j a) + ∑ i : Fin M, u a i • var i).coeff T *
                (∏ r ∈ s, (C (j r) + ∑ i : Fin M, u r i • var i)).coeff (S \ T) =
            ∑ i ∈ S, u a i *
              (∏ r ∈ s, (C (j r) + ∑ i : Fin M, u r i • var i)).coeff (S.erase i) := by
          rw [← Finset.sum_subset (s₁ := S.image (fun i => ({i} : Finset (Fin M))))]
          · rw [Finset.sum_image (by intro x _ y _ h; simpa using h)]
            refine Finset.sum_congr rfl fun i hi => ?_
            have h1 : (C (j a) + ∑ i' : Fin M, u a i' • var i').coeff {i} = u a i := by
              rw [add_coeff, C_coeff, if_neg (Finset.singleton_ne_empty i), zero_add, coeff_sum]
              rw [Finset.sum_eq_single i]
              · simp
              · intro i' _ hne
                simp [Finset.singleton_injective.ne hne.symm]
              · intro h; exact (h (Finset.mem_univ i)).elim
            rw [h1, Finset.sdiff_singleton_eq_erase]
          · intro T hT
            rcases Finset.mem_image.mp hT with ⟨i, hi, rfl⟩
            exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi)
          · intro T hT hnot
            by_cases hT0 : T = ∅
            · subst hT0
              rw [Finset.sdiff_empty, hbig S (by rw [hS, Finset.card_insert_of_notMem ha]; omega),
                mul_zero]
            · have hzero : (C (j a) + ∑ i : Fin M, u a i • var i).coeff T = 0 := by
                rw [add_coeff, C_coeff, if_neg hT0, zero_add, coeff_sum]
                refine Finset.sum_eq_zero fun i _ => ?_
                have hne : T ≠ {i} := by
                  intro h
                  subst h
                  have hiS : i ∈ S := Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hT)
                  exact hnot (Finset.mem_image.mpr ⟨i, hiS, rfl⟩)
                simp [hne]
              rw [hzero, zero_mul]
        rw [hlhs]
        have hS' : ∀ i ∈ S, (S.erase i).card = s.card := by
          intro i hi
          rw [Finset.card_erase_of_mem hi, hS, Finset.card_insert_of_notMem ha]
          omega
        trans ∑ i : {i // i ∈ S}, u a i.1 *
            ∑ g : {r // r ∈ s} ≃ {x // x ∈ S.erase i.1},
              ∏ r : {r // r ∈ s}, u r.1 (g r).1
        · rw [← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ih (S.erase i.1) (hS' i.1 i.2)]
        · -- Biject `(i, g)` with equivalences `f : {r // r ∈ insert a s} ≃ {x // x ∈ S}` via `i = f ⟨a, _⟩`.
          simp_rw [Finset.mul_sum]
          rw [← Fintype.sum_sigma (f := fun p : Σ i : {i // i ∈ S}, {r // r ∈ s} ≃ {x // x ∈ S.erase i.1} =>
            u a p.1.1 * ∏ r : {r // r ∈ s}, u r.1 (p.2 r).1)]
          let e₁ : Option {r // r ∈ s} ≃ {r // r ∈ insert a s} :=
            { toFun := fun o => o.elim ⟨a, Finset.mem_insert_self a s⟩
                (fun r => ⟨r.1, Finset.mem_insert_of_mem r.2⟩)
              invFun := fun r => if h : r.1 = a then none else
                some ⟨r.1, (Finset.mem_insert.mp r.2).resolve_left h⟩
              left_inv := fun o => by
                cases o with
                | none => simp
                | some r =>
                    have hra : r.1 ≠ a := fun h => ha (h ▸ r.2)
                    simp [hra]
              right_inv := fun r => by
                by_cases h : r.1 = a
                · ext; simp [h]
                · ext; simp [h] }
          let e₂ (i : {i // i ∈ S}) : Option {x // x ∈ S.erase i.1} ≃ {x // x ∈ S} :=
            { toFun := fun o => o.elim i (fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
              invFun := fun x => if h : x.1 = i.1 then none else
                some ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩
              left_inv := fun o => by
                cases o with
                | none => simp
                | some x =>
                    have hxi : x.1 ≠ i.1 := (Finset.mem_erase.mp x.2).1
                    simp [hxi]
              right_inv := fun x => by
                by_cases h : x.1 = i.1
                · ext; simp [h]
                · ext; simp [h] }
          refine Finset.sum_bij
            (fun (p : Σ i : {i // i ∈ S}, {r // r ∈ s} ≃ {x // x ∈ S.erase i.1}) _ =>
              e₁.symm.trans ((Equiv.optionCongr p.2).trans (e₂ p.1)))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ _ p₂ _ heq
            have hi : p₁.1 = p₂.1 := by
              have hval := congr_arg (fun f => f ⟨a, Finset.mem_insert_self a s⟩) heq
              simpa [e₁, e₂] using hval
            cases p₁ with | mk i₁ g₁ =>
            cases p₂ with | mk i₂ g₂ =>
            dsimp at hi
            subst hi
            refine Sigma.ext rfl (heq_of_eq ?_)
            ext r
            have hval := congr_arg (fun f => (f ⟨r.1, Finset.mem_insert_of_mem r.2⟩).1) heq
            have hra : r.1 ≠ a := fun h => ha (h ▸ r.2)
            have hgeq : g₁ r = g₂ r := by simpa [e₁, e₂, hra] using hval
            exact congr_arg (fun y : {x // x ∈ S.erase i₁.1} => y.1.1) hgeq
          · intro f _
            let i : {i // i ∈ S} := f ⟨a, Finset.mem_insert_self a s⟩
            let g : {r // r ∈ s} ≃ {x // x ∈ S.erase i.1} :=
              { toFun := fun r => ⟨(f ⟨r.1, Finset.mem_insert_of_mem r.2⟩).1,
                  Finset.mem_erase.mpr ⟨by
                    intro h
                    have hinj : (⟨r.1, Finset.mem_insert_of_mem r.2⟩ : {r // r ∈ insert a s}) =
                        ⟨a, Finset.mem_insert_self a s⟩ := f.injective (Subtype.ext h)
                    have hreq : r.1 = a := congr_arg Subtype.val hinj
                    exact ha (hreq ▸ r.2),
                    (f ⟨r.1, Finset.mem_insert_of_mem r.2⟩).2⟩⟩
                invFun := fun x => ⟨(f.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩).1, by
                  have hmem := (f.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩).2
                  rcases Finset.mem_insert.mp hmem with heq | hmem'
                  · exfalso
                    have hf : f ⟨a, Finset.mem_insert_self a s⟩ = ⟨x.1, Finset.mem_of_mem_erase x.2⟩ := by
                      have h1 : (⟨a, Finset.mem_insert_self a s⟩ : {r // r ∈ insert a s}) =
                          f.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩ := Subtype.ext heq.symm
                      rw [h1, f.apply_symm_apply]
                    exact (Finset.mem_erase.mp x.2).1 (congr_arg Subtype.val hf.symm)
                  · exact hmem'⟩
                left_inv := fun r => by ext; simp
                right_inv := fun x => by ext; simp }
            refine ⟨⟨i, g⟩, Finset.mem_univ _, ?_⟩
            ext r
            by_cases h : r.1 = a
            · have hr : r = ⟨a, Finset.mem_insert_self a s⟩ := Subtype.ext h
              subst hr
              simp [e₁, e₂, i]
            · simp [e₁, e₂, g, h]
          · intro p _
            let f := e₁.symm.trans ((Equiv.optionCongr p.2).trans (e₂ p.1))
            have hprod : ∏ r : {r // r ∈ insert a s}, u r.1 (f r).1 =
                ∏ o : Option {r // r ∈ s}, u (e₁ o).1 (f (e₁ o)).1 :=
              (Fintype.prod_equiv e₁ _ _ (fun _ => rfl)).symm
            rw [hprod, Fintype.prod_option]
            congr 1
            · simp [f, e₁, e₂]
            · refine Finset.prod_congr rfl fun r _ => ?_
              have hra : r.1 ≠ a := fun h => ha (h ▸ r.2)
              simp [f, e₁, e₂, hra]
  rw [hgen Finset.univ Finset.univ rfl]
  let eU : {x : Fin M // x ∈ (Finset.univ : Finset (Fin M))} ≃ Fin M := Equiv.subtypeUnivEquiv Finset.mem_univ
  refine Finset.sum_bij (fun f _ => eU.symm.trans (f.trans eU))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro f₁ _ f₂ _ h
    ext x
    have hval := congr_arg (fun σ => σ x.1) h
    have hfeq : f₁ x = f₂ x := by simpa [eU] using hval
    exact congr_arg (fun y : {x : Fin M // x ∈ Finset.univ} => y.1.1) hfeq
  · intro σ _
    refine ⟨eU.trans (σ.trans eU.symm), Finset.mem_univ _, ?_⟩
    ext x; simp [eU]
  · intro f _
    exact (Fintype.prod_equiv eU _ _ (fun _ => rfl))

end CommRing

section RatExp

/-- Finite exponential polynomial on `SubsetAlg M ℚ`. -/
def sexp (u : SubsetAlg M ℚ) : SubsetAlg M ℚ :=
  ∑ k ∈ Finset.range (M + 1), ((k.factorial : ℚ)⁻¹) • u ^ k

lemma sexp_coeff_empty {u : SubsetAlg M ℚ} (hu : u.coeff ∅ = 0) :
    (sexp u).coeff ∅ = 1 := by
  rw [sexp, coeff_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [coeff_empty_pow, hu, zero_pow hk]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos M))).elim

lemma sexp_add {u v : SubsetAlg M ℚ} (hu : u.coeff ∅ = 0) (hv : v.coeff ∅ = 0) :
    sexp (u + v) = sexp u * sexp v := by
  have hterm : ∀ n : ℕ, ((n.factorial : ℚ)⁻¹) • (u + v) ^ n =
      ∑ p ∈ Finset.antidiagonal n,
        (((p.1.factorial : ℚ)⁻¹) • u ^ p.1) * (((p.2.factorial : ℚ)⁻¹) • v ^ p.2) := by
    intro n
    rw [add_pow, Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (((a.factorial : ℚ)⁻¹) • u ^ a) * (((b.factorial : ℚ)⁻¹) • v ^ b))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac : (n.choose k : ℚ) * (n.factorial : ℚ)⁻¹ =
        (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ := by
      have h1 : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnkf : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hkf, hnkf, hnf]
      linarith
    have hnat : ((n.choose k : ℕ) : SubsetAlg M ℚ) = C (n.choose k : ℚ) := by simp [map_natCast]
    rw [hnat, ← C_mul_eq_smul, ← C_mul_eq_smul, ← C_mul_eq_smul]
    calc C (n.factorial : ℚ)⁻¹ * (u ^ k * v ^ (n - k) * C (n.choose k : ℚ))
        = C ((n.choose k : ℚ) * (n.factorial : ℚ)⁻¹) * (u ^ k * v ^ (n - k)) := by
            rw [map_mul]; ring
      _ = C ((k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹) * (u ^ k * v ^ (n - k)) := by
            rw [hfac]
      _ = C (k.factorial : ℚ)⁻¹ * u ^ k * (C ((n - k).factorial : ℚ)⁻¹ * v ^ (n - k)) := by
            rw [map_mul]; ring
  rw [sexp, sexp, sexp]
  simp_rw [hterm]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', ← Finset.sum_product']
  -- Both sides sum `((a!⁻¹) • u^a) * ((b!⁻¹) • v^b)` over pairs `(a, b)` with `a + b ≤ M`
  -- (and on RHS, terms with `a + b > M` vanish because `(u^a * v^b).coeff S = 0` when `a + b > |S|`).
  have hvan : ∀ a b : ℕ, M < a + b → u ^ a * v ^ b = 0 := by
    intro a b hab
    ext S
    rw [mul_coeff, zero_coeff]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hcard : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
    have hSle : S.card ≤ M := by
      calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
        _ = M := by simp
    by_cases hTa : T.card < a
    · rw [pow_coeff_eq_zero_of_card_lt hu a T hTa, zero_mul]
    · have hSb : (S \ T).card < b := by omega
      rw [pow_coeff_eq_zero_of_card_lt hv b (S \ T) hSb, mul_zero]
  symm
  rw [← Finset.sum_subset (s₁ := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      (fun p => p.1 + p.2 < M + 1))]
  · refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨hp.2, trivial⟩
    · intro p₁ _ p₂ _ h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hq
      refine ⟨q.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact Sigma.ext hq.2 HEq.rfl
    · intro _ _; rfl
  · exact Finset.filter_subset _ _
  · intro p hp hnot
    simp only [Finset.mem_filter, hp, true_and, not_lt] at hnot
    have : M < p.1 + p.2 := by omega
    rw [smul_mul_smul_comm, hvan p.1 p.2 this, smul_zero]

/-- Unique square root with constant term `1` in `SubsetAlg M ℚ`. -/
lemma eq_of_sq_eq_of_coeff_empty_eq_one {p q : SubsetAlg M ℚ}
    (hp : p.coeff ∅ = 1) (hq : q.coeff ∅ = 1) (hsq : p ^ 2 = q ^ 2) :
    p = q := by
  have hdiff : (p - q) * (p + q) = 0 := by
    have : (p - q) * (p + q) = p ^ 2 - q ^ 2 := by ring
    rw [this, hsq, sub_self]
  have hzero : ∀ n : ℕ, ∀ S : Finset (Fin M), S.card = n → (p - q).coeff S = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro S hSn
        have h0 : ((p - q) * (p + q)).coeff S = 0 := by rw [hdiff]; rfl
        rw [mul_coeff] at h0
        rw [Finset.sum_eq_single S] at h0
        · simp only [Finset.sdiff_self, add_coeff, hp, hq] at h0
          linarith
        · intro T hT hTS
          have hsub : T ⊆ S := Finset.mem_powerset.mp hT
          have hlt : T.card < n := by
            rw [← hSn]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hTS⟩)
          rw [ih T.card hlt T rfl, zero_mul]
        · intro h; exact (h (Finset.mem_powerset.mpr (le_refl S))).elim
  ext S
  have := hzero S.card S rfl
  rw [sub_coeff] at this
  linarith

/-- Jacobi's identity for matrices with nilpotent entries in `SubsetAlg M ℚ`:
`det (1 - A) = sexp (- ∑_{k=1}^M (1/k) tr(A^k))`. -/
theorem det_one_sub_eq_sexp {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α (SubsetAlg M ℚ))
    (hA : ∀ x y, (A x y).coeff ∅ = 0) :
    (1 - A).det =
      sexp (- ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℚ)⁻¹ • (A ^ (k + 1)).trace) := by
  -- Work in `Polynomial (SubsetAlg M ℚ)`:
  -- let `B = 1 - X • A.map C`, `f = B.det`, `u(X) = - ∑_{k=0}^{M-1} (k+1)⁻¹ X^{k+1} tr(A^{k+1})`.
  let R := SubsetAlg M ℚ
  let AC : Matrix α α (Polynomial R) := A.map Polynomial.C
  let B : Matrix α α (Polynomial R) := 1 - (Polynomial.X : Polynomial R) • AC
  let f : Polynomial R := B.det
  let invB : Matrix α α (Polynomial R) :=
    ∑ k ∈ Finset.range (M + 1), (Polynomial.X : Polynomial R) ^ k • (AC ^ k)
  have hACpow : ∀ k : ℕ, AC ^ k = (A ^ k).map Polynomial.C := by
    intro k
    induction k with
    | zero =>
        ext x y
        by_cases h : x = y <;> simp [h]
    | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        ext x y
        simp [AC, Matrix.mul_apply, map_sum]
  have hAC_nilp : AC ^ (M + 1) = 0 := by
    rw [hACpow, matrix_pow_succ_eq_zero hA]
    ext x y; simp
  have hB_inv : invB * B = 1 := by
    have hmul : invB * B =
        (∑ k ∈ Finset.range (M + 1), (Polynomial.X : Polynomial R) ^ k • AC ^ k) -
        (∑ k ∈ Finset.range (M + 1), (Polynomial.X : Polynomial R) ^ (k + 1) • AC ^ (k + 1)) := by
      simp only [invB, B, mul_sub, mul_one, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ, ← pow_succ]
    rw [hmul, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun k => (Polynomial.X : Polynomial R) ^ k • AC ^ k) (M + 1)]
    simp [hAC_nilp]
  have hadj : B.adjugate = f • invB := by
    calc B.adjugate = B.adjugate * (B * invB) := by
            have h1 : B * invB = 1 := by
              have hmul : B * invB =
                  (∑ k ∈ Finset.range (M + 1), (Polynomial.X : Polynomial R) ^ k • AC ^ k) -
                  (∑ k ∈ Finset.range (M + 1), (Polynomial.X : Polynomial R) ^ (k + 1) • AC ^ (k + 1)) := by
                simp only [invB, B, Finset.mul_sum, sub_mul, one_mul, Finset.sum_sub_distrib]
                congr 1
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ', ← pow_succ']
              rw [hmul, ← Finset.sum_sub_distrib,
                Finset.sum_range_sub' (fun k => (Polynomial.X : Polynomial R) ^ k • AC ^ k) (M + 1)]
              simp [hAC_nilp]
            rw [h1, mul_one]
      _ = (B.adjugate * B) * invB := (Matrix.mul_assoc _ _ _).symm
      _ = (f • (1 : Matrix α α (Polynomial R))) * invB := by rw [Matrix.adjugate_mul]
      _ = f • invB := by rw [smul_mul_assoc, one_mul]
  -- Differentiate `f = B.det` directly via Leibniz expansion + cofactor formula!
  have hf_deriv : f.derivative =
      f * (- ∑ k ∈ Finset.range M, (Polynomial.X : Polynomial R) ^ k * Polynomial.C (A ^ (k + 1)).trace) := by
    -- Step 1: `f.derivative = ∑ x : α, (B.updateRow x (fun y => - AC x y)).det`
    have hderiv_det : f.derivative =
        ∑ x : α, (B.updateRow x (fun y => -AC x y)).det := by
      simp only [f, Matrix.det_apply]
      rw [map_sum]
      have hterm_deriv : ∀ σ : Equiv.Perm α,
          (Polynomial.derivative (Equiv.Perm.sign σ • ∏ x : α, B (σ x) x)) =
          ∑ x : α, Equiv.Perm.sign σ •
            ∏ y : α, (B.updateRow (σ x) (fun z => -AC (σ x) z)) (σ y) y := by
        intro σ
        have hprod_deriv : ∀ (s : Finset α) (g : α → Polynomial R),
            Polynomial.derivative (∏ x ∈ s, g x) =
              ∑ x ∈ s, Polynomial.derivative (g x) * ∏ y ∈ s.erase x, g y := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.mul_sum,
                Finset.sum_insert ha, Finset.erase_insert ha]
              congr 1
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxa : x ≠ a := fun h => ha (h ▸ hx)
              have hnot : a ∉ s.erase x := fun h => ha (Finset.mem_of_mem_erase h)
              rw [Finset.erase_insert_of_ne hxa.symm, Finset.prod_insert hnot]
              ring
        simp only [Units.smul_def, map_zsmul]
        rw [hprod_deriv, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        have hderiv_entry : Polynomial.derivative (B (σ x) x) = -AC (σ x) x := by
          by_cases h : σ x = x
          · simp [B, AC, h]
          · simp [B, AC, h]
        rw [hderiv_entry]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
        congr 1
        · rw [Matrix.updateRow_self]
        · refine Finset.prod_congr rfl fun y hy => ?_
          have hne : σ y ≠ σ x := fun h => (Finset.mem_erase.mp hy).1 (σ.injective h)
          rw [Matrix.updateRow_ne hne]
      rw [Finset.sum_congr rfl fun σ _ => hterm_deriv σ]
      -- Reindex inner sum over `x` via `σ x` for each `σ`:
      have hswap : ∀ σ : Equiv.Perm α,
          ∑ x : α, Equiv.Perm.sign σ •
              ∏ y : α, (B.updateRow (σ x) (fun z => -AC (σ x) z)) (σ y) y =
          ∑ x : α, Equiv.Perm.sign σ •
              ∏ y : α, (B.updateRow x (fun z => -AC x z)) (σ y) y := fun σ =>
        Fintype.sum_equiv σ _ _ (fun _ => rfl)
      rw [Finset.sum_congr rfl fun σ _ => hswap σ, Finset.sum_comm]
    rw [hderiv_det]
    -- Step 2: By cofactor expansion (`Matrix.adjugate_apply` + multilinearity of `det` in row `x`),
    -- `(B.updateRow x (-AC x)).det = ∑ y, (-AC x y) * B.adjugate y x`.
    have hcof : ∀ x : α, (B.updateRow x (fun y => -AC x y)).det =
        ∑ y : α, (-AC x y) * B.adjugate y x := by
      intro x
      have hrow : (fun y : α => -AC x y) = ∑ y ∈ Finset.univ, (-AC x y) • Pi.single y (1 : Polynomial R) := by
        ext z
        simp [Finset.sum_apply, Pi.single_apply]
      have hsum_det : ∀ (s : Finset α) (g : α → α → Polynomial R),
          (B.updateRow x (∑ y ∈ s, g y)).det = ∑ y ∈ s, (B.updateRow x (g y)).det := by
        intro s g
        induction s using Finset.induction_on with
        | empty => exact Matrix.det_eq_zero_of_row_eq_zero x (fun y => by simp)
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, Finset.sum_insert ha]
      rw [hrow, hsum_det]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.det_updateRow_smul, ← Matrix.adjugate_apply]
    simp_rw [hcof]
    -- Step 3: `∑ x, ∑ y, (-AC x y) * B.adjugate y x = (-AC * B.adjugate).trace = f * (- ∑ k < M, X^k • C tr(A^{k+1}))`.
    have htr : ∑ x : α, ∑ y : α, (-AC x y) * B.adjugate y x = ((-AC) * B.adjugate).trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [htr, hadj, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have hmul_inv : (-AC) * invB =
        - ∑ k ∈ Finset.range (M + 1), (Polynomial.X : Polynomial R) ^ k • AC ^ (k + 1) := by
      simp only [invB, neg_mul, Matrix.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, pow_succ']
    rw [hmul_inv, Matrix.trace_neg, Matrix.trace_sum, Finset.sum_range_succ, hAC_nilp, smul_zero,
      Matrix.trace_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, hACpow]
    congr 1
    simp [Matrix.trace, Matrix.diag, map_sum]
  -- Step 4: Solve the ODE `f' = f * u'` in `Polynomial (SubsetAlg M ℚ)` with `f(0) = 1`.
  let u : Polynomial R :=
    - ∑ k ∈ Finset.range M,
      Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹ • (A ^ (k + 1)).trace) * Polynomial.X ^ (k + 1)
  have hu_deriv : u.derivative =
      - ∑ k ∈ Finset.range M, (Polynomial.X : Polynomial R) ^ k * Polynomial.C (A ^ (k + 1)).trace := by
    simp only [u, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow]
    have hmul : Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹ • (A ^ (k + 1)).trace) *
        Polynomial.C ((k + 1 : ℕ) : R) = Polynomial.C (A ^ (k + 1)).trace := by
      rw [← Polynomial.C_mul]
      congr 1
      ext S
      have hnat : ((k + 1 : ℕ) : R) = C ((k + 1 : ℕ) : ℚ) := by simp [map_natCast]
      rw [hnat, mul_comm, C_mul_eq_smul, smul_smul]
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      simp only [smul_coeff, Nat.cast_add, Nat.cast_one]
      field_simp [hne]
    rw [← mul_assoc, hmul, mul_comm]
    simp only [Nat.add_sub_cancel]
  -- Nilpotency of polynomials with `coeff ∅ = 0` on every coefficient:
  have hpoly_nilp : ∀ (p q : Polynomial R),
      (∀ n, (p.coeff n).coeff ∅ = 0) → (∀ n, (q.coeff n).coeff ∅ = 0) →
      p ^ M * q = 0 := by
    intro p q hp hq
    have hpow : ∀ (k : ℕ) (n : ℕ) (S : Finset (Fin M)),
        S.card < k → ((p ^ k).coeff n).coeff S = 0 := by
      intro k
      induction k with
      | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
      | succ k ih =>
          intro n S hS
          rw [pow_succ, Polynomial.coeff_mul, coeff_sum]
          refine Finset.sum_eq_zero fun ab _ => ?_
          rw [mul_coeff]
          refine Finset.sum_eq_zero fun T hT => ?_
          have hTS : T ⊆ S := Finset.mem_powerset.mp hT
          by_cases hTs : S \ T = ∅
          · rw [hTs, hp ab.2, mul_zero]
          · have hpos : 0 < (S \ T).card :=
              Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTs)
            have hcard : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
            rw [ih ab.1 T (by omega), zero_mul]
    ext n S
    rw [Polynomial.coeff_zero, zero_coeff, Polynomial.coeff_mul, coeff_sum]
    refine Finset.sum_eq_zero fun ab _ => ?_
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hSle : S.card ≤ M := by
      calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
        _ = M := by simp
    by_cases hTs : S \ T = ∅
    · rw [hTs, hq ab.2, mul_zero]
    · have hpos : 0 < (S \ T).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTs)
      have hcard : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
      rw [hpow M ab.1 T (by omega), zero_mul]
  have htr_empty : ∀ k : ℕ, ((A ^ (k + 1)).trace).coeff ∅ = 0 := by
    intro k
    rw [Matrix.trace, coeff_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    exact matrix_pow_coeff_eq_zero_of_card_lt hA (k + 1) x x ∅ (by simp)
  have hu_empty : ∀ n, (u.coeff n).coeff ∅ = 0 := by
    intro n
    simp only [u, Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
    rw [neg_coeff, coeff_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · rw [smul_coeff, htr_empty k, mul_zero]
    · rfl
  have hu'_empty : ∀ n, (u.derivative.coeff n).coeff ∅ = 0 := by
    intro n
    rw [Polynomial.coeff_derivative]
    have hnat : ((n : R) + 1) = C ((n + 1 : ℕ) : ℚ) := by simp [map_natCast]
    rw [mul_comm, hnat, C_mul_eq_smul, smul_coeff, hu_empty (n + 1), mul_zero]
  let g_inv : Polynomial R :=
    ∑ k ∈ Finset.range (M + 1), Polynomial.C (C ((k.factorial : ℚ)⁻¹)) * (-u) ^ k
  have hg_inv_deriv : g_inv.derivative = - u.derivative * g_inv := by
    simp only [g_inv, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_pow]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero]
    have hterm : ∀ k ∈ Finset.range M,
        Polynomial.C (C (((k + 1).factorial : ℚ)⁻¹)) *
          (Polynomial.C ((k + 1 : ℕ) : R) * (-u) ^ k * (-u).derivative) =
        (-u).derivative * (Polynomial.C (C ((k.factorial : ℚ)⁻¹)) * (-u) ^ k) := by
      intro k _
      have hfac : C (((k + 1).factorial : ℚ)⁻¹) * ((k + 1 : ℕ) : R) = C ((k.factorial : ℚ)⁻¹) := by
        have hnat : ((k + 1 : ℕ) : R) = C ((k + 1 : ℕ) : ℚ) := by simp [map_natCast]
        rw [hnat, ← map_mul]
        congr 1
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hne]
      rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, hfac]
      ring
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hlast : (-u).derivative * (Polynomial.C (C ((M.factorial : ℚ)⁻¹)) * (-u) ^ M) = 0 := by
      have hnilp : (-u) ^ M * (-u).derivative = 0 :=
        hpoly_nilp (-u) (-u).derivative
          (fun n => by rw [Polynomial.coeff_neg, neg_coeff, hu_empty n, neg_zero])
          (fun n => by rw [map_neg, Polynomial.coeff_neg, neg_coeff, hu'_empty n, neg_zero])
      calc (-u).derivative * (Polynomial.C (C ((M.factorial : ℚ)⁻¹)) * (-u) ^ M)
          = Polynomial.C (C ((M.factorial : ℚ)⁻¹)) * ((-u) ^ M * (-u).derivative) := by ring
        _ = 0 := by rw [hnilp, mul_zero]
    rw [map_neg] at hlast ⊢
    rw [Finset.sum_range_succ, mul_add, hlast, add_zero]
  have hprod_deriv : (f * g_inv).derivative = 0 := by
    rw [Polynomial.derivative_mul, hf_deriv, ← hu_deriv, hg_inv_deriv]
    ring
  have hprod_const : f * g_inv = Polynomial.C ((f * g_inv).coeff 0) := by
    apply Polynomial.ext
    intro n
    cases n with
    | zero => simp
    | succ n =>
        rw [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero n)]
        have h0 : (f * g_inv).derivative.coeff n = 0 := by rw [hprod_deriv]; simp
        rw [Polynomial.coeff_derivative] at h0
        ext S
        have hnat : ((n : R) + 1) = C ((n + 1 : ℕ) : ℚ) := by simp [map_natCast]
        rw [mul_comm, hnat, C_mul_eq_smul] at h0
        have hS := congr_arg (fun r : R => r.coeff S) h0
        simp only [smul_coeff, zero_coeff] at hS
        have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        exact (mul_eq_zero.mp hS).resolve_left hne
  have hprod_eval0 : (f * g_inv).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul]
    have hf0 : f.eval 0 = 1 := by
      have hmap : B.map (Polynomial.evalRingHom 0) = 1 := by
        apply Matrix.ext
        intro x y
        by_cases h : x = y <;> simp [B, h, Matrix.one_apply]
      calc f.eval 0 = Polynomial.evalRingHom 0 B.det := rfl
        _ = (B.map (Polynomial.evalRingHom 0)).det := by
            simpa using RingHom.map_det (Polynomial.evalRingHom 0) B
        _ = 1 := by rw [hmap, Matrix.det_one]
    have hu0 : u.eval 0 = 0 := by
      simp [u, Polynomial.eval_finsetSum]
    have hg0 : g_inv.eval 0 = 1 := by
      simp only [g_inv, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_neg, hu0, neg_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [zero_pow hk]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos M))).elim
    rw [hf0, hg0, mul_one]
  have hprod_one : f * g_inv = 1 := by
    rw [hprod_const, hprod_eval0, map_one]
  -- Evaluate at `X = 1`:
  have heval1 := congr_arg (Polynomial.eval 1) hprod_one
  rw [Polynomial.eval_mul, Polynomial.eval_one] at heval1
  have hf1 : f.eval 1 = (1 - A).det := by
    have hmap : B.map (Polynomial.evalRingHom 1) = 1 - A := by
      apply Matrix.ext
      intro x y
      by_cases h : x = y <;> simp [B, AC, h]
    calc f.eval 1 = Polynomial.evalRingHom 1 B.det := rfl
      _ = (B.map (Polynomial.evalRingHom 1)).det := by
          simpa using RingHom.map_det (Polynomial.evalRingHom 1) B
      _ = (1 - A).det := by rw [hmap]
  have hu1 : u.eval 1 = - ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℚ)⁻¹ • (A ^ (k + 1)).trace := by
    simp [u, Polynomial.eval_finsetSum]
  have hg1 : g_inv.eval 1 = sexp (- (u.eval 1)) := by
    simp only [g_inv, sexp, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_neg]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [C_mul_eq_smul]
  rw [hf1, hg1] at heval1
  have hu1_empty : (u.eval 1).coeff ∅ = 0 := by
    rw [hu1, neg_coeff, coeff_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_coeff, htr_empty k, mul_zero]
  have hsexp_inv : sexp (- (u.eval 1)) * sexp (u.eval 1) = 1 := by
    rw [← sexp_add (by rw [neg_coeff, hu1_empty, neg_zero]) hu1_empty, neg_add_cancel]
    rw [sexp, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; rw [zero_pow hk, smul_zero]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos M))).elim
  calc (1 - A).det = (1 - A).det * (sexp (- (u.eval 1)) * sexp (u.eval 1)) := by
          rw [hsexp_inv, mul_one]
    _ = ((1 - A).det * sexp (- (u.eval 1))) * sexp (u.eval 1) := (mul_assoc _ _ _).symm
    _ = sexp (u.eval 1) := by rw [heval1, one_mul]
    _ = sexp (- ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℚ)⁻¹ • (A ^ (k + 1)).trace) := by rw [hu1]

end RatExp

end SubsetAlg
end BGS
