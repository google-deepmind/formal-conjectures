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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Håstad's Switching Lemma (Razborov's Proof) and Exact Depth-2 Parity Lower Bounds

This file formalizes Håstad's (1986) Switching Lemma via Razborov's (1995) bijective encoding
proof using canonical decision trees, together with exact depth-2 parity lower bounds:

1. **Restrictions, `w`-DNFs, and Decision Trees**:
   - `Restriction n := Fin n → Option Bool`, `Restriction.stars`, `Restriction.starCount`,
     `restrictionsWithStars n s`, and the exact count
     `card_restrictionsWithStars : (restrictionsWithStars n s).card = n.choose s * 2 ^ (n - s)`.
   - `Literal n`, `Term n`, `DNF n`, `Term.NodupVars`, `DNF.IsWidth`, and `DecisionTree n`.
2. **Canonical Decision Tree**:
   - `canonicalDT (F : DNF n) (ρ : Restriction n) : DecisionTree n` defined by well-founded
     recursion on `ρ.starCount` (via `canonicalDTGo`).
   - `canonicalDT_correct`: `(canonicalDT F ρ).eval x = F.eval (ρ.extend x)`.
   - `canonicalDT_depth_le_starCount`: `(canonicalDT F ρ).depth ≤ ρ.starCount`.
3. **Razborov's Bijective Encoding Proof of Håstad's Switching Lemma**:
   - `badRestrictions F s d`: restrictions with `s` stars whose canonical decision tree has
     depth at least `d`.
   - `switching_lemma_card`:
     `(badRestrictions F s d).card ≤ (restrictionsWithStars n (s - d)).card * (4 * w) ^ d`
     (and `badRestrictions_eq_empty_of_lt` when `s < d`).
   - `switching_lemma_nat`, `switching_lemma_prob`, and `switching_lemma_prob_half`:
     exact `ℕ` and `ℚ` Håstad Switching Lemma bounds
     `((badRestrictions F s d).card : ℚ) / (restrictionsWithStars n s).card ≤ ((8 * w * s : ℚ) / (n - s + 1)) ^ d`
     and `≤ ((16 * w * s : ℚ) / n) ^ d` for `2 * s ≤ n`, `0 < n`.
4. **Exact Depth-2 Parity Lower Bounds**:
   - `parity n`, `parity_flip_coord`.
   - `parity_decisionTree_depth_ge` and matching `exists_decisionTree_parity`.
   - `parity_dnf_term_width_ge`, `parity_dnf_term_width_eq`, and `parity_dnf_size_ge`
     (every DNF computing `parity n` for `n ≥ 1` has at least `2 ^ (n - 1)` terms).

*References:*
- J. Håstad, *Almost optimal lower bounds for small depth circuits*, STOC 1986, 6–20.
- A. A. Razborov, *Bounded arithmetic and lower bounds in Boolean complexity*,
  Feasible Mathematics II, Birkhäuser, 1995, 344–386.
- P. Beame, *A switching lemma primer*, Technical Report UW-CSE-95-07-01, 1994.
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Chapter 11.
-/

@[expose] public section

namespace ComplexityTheory

/-! ## Section 1: Restrictions, Literals, Terms, DNFs, and Decision Trees -/

/-- A restriction on `n` Boolean variables: `none` denotes a free variable (`*`), and `some b`
fixes the variable to `b`. -/
abbrev Restriction (n : ℕ) := Fin n → Option Bool

namespace Restriction

/-- The set of free (star) variables of a restriction `ρ`. -/
def stars {n : ℕ} (ρ : Restriction n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ρ i = none)

/-- The number of free (star) variables of a restriction `ρ`. -/
def starCount {n : ℕ} (ρ : Restriction n) : ℕ :=
  ρ.stars.card

/-- Fix variable `i` to Boolean value `b` in restriction `ρ`. -/
def set {n : ℕ} (ρ : Restriction n) (i : Fin n) (b : Bool) : Restriction n :=
  Function.update ρ i (some b)

/-- Unset variable `i` (back to `*` / `none`) in restriction `ρ`. -/
def unset {n : ℕ} (ρ : Restriction n) (i : Fin n) : Restriction n :=
  Function.update ρ i none

/-- Extend a restriction `ρ` by a total Boolean assignment `x` on the free variables. -/
def extend {n : ℕ} (ρ : Restriction n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => (ρ i).getD (x i)

/-- `ρ'` extends `ρ` if every variable fixed by `ρ` keeps the same value in `ρ'`. -/
def Extends {n : ℕ} (ρ' ρ : Restriction n) : Prop :=
  ∀ i b, ρ i = some b → ρ' i = some b

@[simp]
lemma mem_stars_iff {n : ℕ} {ρ : Restriction n} {i : Fin n} :
    i ∈ ρ.stars ↔ ρ i = none := by
  simp [stars]

lemma starCount_le {n : ℕ} (ρ : Restriction n) : ρ.starCount ≤ n := by
  simpa [starCount] using Finset.card_le_univ ρ.stars

@[simp]
lemma set_same {n : ℕ} (ρ : Restriction n) (i : Fin n) (b : Bool) :
    ρ.set i b i = some b := by
  simp [set]

lemma set_of_ne {n : ℕ} (ρ : Restriction n) {i j : Fin n} (h : j ≠ i) (b : Bool) :
    ρ.set i b j = ρ j := by
  simp [set, h]

@[simp]
lemma unset_same {n : ℕ} (ρ : Restriction n) (i : Fin n) :
    ρ.unset i i = none := by
  simp [unset]

lemma unset_of_ne {n : ℕ} (ρ : Restriction n) {i j : Fin n} (h : j ≠ i) :
    ρ.unset i j = ρ j := by
  simp [unset, h]

lemma stars_set_of_none {n : ℕ} {ρ : Restriction n} {i : Fin n} (hi : ρ i = none) (b : Bool) :
    (ρ.set i b).stars = ρ.stars.erase i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [set]
  · simp [set, hj]

lemma starCount_set_of_none {n : ℕ} {ρ : Restriction n} {i : Fin n} (hi : ρ i = none)
    (b : Bool) : (ρ.set i b).starCount = ρ.starCount - 1 := by
  rw [starCount, stars_set_of_none hi b, Finset.card_erase_of_mem (mem_stars_iff.mpr hi)]
  rfl

lemma starCount_set_lt_of_none {n : ℕ} {ρ : Restriction n} {i : Fin n} (hi : ρ i = none)
    (b : Bool) : (ρ.set i b).starCount < ρ.starCount := by
  rw [starCount_set_of_none hi b]
  have hpos : 0 < ρ.starCount := Finset.card_pos.mpr ⟨i, mem_stars_iff.mpr hi⟩
  omega

lemma stars_set_of_isSome {n : ℕ} {ρ : Restriction n} {i : Fin n} {c : Bool}
    (hi : ρ i = some c) (b : Bool) : (ρ.set i b).stars = ρ.stars := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [set, hi]
  · simp [set, hj]

lemma starCount_set_of_isSome {n : ℕ} {ρ : Restriction n} {i : Fin n} {c : Bool}
    (hi : ρ i = some c) (b : Bool) : (ρ.set i b).starCount = ρ.starCount := by
  simp [starCount, stars_set_of_isSome hi b]

lemma extend_set_eq_of_eq {n : ℕ} {ρ : Restriction n} {i : Fin n} {b : Bool}
    {x : Fin n → Bool} (hi : ρ i = none) (hx : x i = b) :
    (ρ.set i b).extend x = ρ.extend x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [extend, set, hi, hx]
  · simp [extend, set, hj]

lemma extend_set {n : ℕ} (ρ : Restriction n) (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    (ρ.set i b).extend x = Function.update (ρ.extend x) i b := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [extend, set]
  · simp [extend, set, hj]

lemma Extends.refl {n : ℕ} (ρ : Restriction n) : ρ.Extends ρ :=
  fun _ _ h => h

lemma Extends.trans {n : ℕ} {ρ₂ ρ₁ ρ₀ : Restriction n}
    (h₂ : ρ₂.Extends ρ₁) (h₁ : ρ₁.Extends ρ₀) : ρ₂.Extends ρ₀ :=
  fun i b h => h₂ i b (h₁ i b h)

lemma set_extends_of_none {n : ℕ} {ρ : Restriction n} {i : Fin n}
    (hi : ρ i = none) (b : Bool) : (ρ.set i b).Extends ρ := by
  intro j c hj
  have hne : j ≠ i := by
    intro heq
    subst heq
    simp [hi] at hj
  rw [set_of_ne ρ hne b, hj]

end Restriction

/-- The finset of all restrictions on `n` variables having exactly `s` stars (`none` entries). -/
def restrictionsWithStars (n s : ℕ) : Finset (Restriction n) :=
  Finset.univ.filter (fun ρ => ρ.starCount = s)

/-- Exact cardinality of restrictions on `n` variables with `s` stars:
`|(restrictionsWithStars n s)| = n.choose s * 2 ^ (n - s)`. -/
theorem card_restrictionsWithStars (n s : ℕ) :
    (restrictionsWithStars n s).card = n.choose s * 2 ^ (n - s) := by
  classical
  have hmap :
      ∀ ρ ∈ restrictionsWithStars n s,
        ρ.stars ∈ (Finset.univ : Finset (Fin n)).powersetCard s := by
    intro ρ hρ
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    exact (Finset.mem_filter.mp hρ).2
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfiber :
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ((restrictionsWithStars n s).filter (fun ρ => ρ.stars = S)).card = 2 ^ (n - s) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hcardS : S.card = s := hS.2
    let e : {ρ : Restriction n // ρ ∈ (restrictionsWithStars n s).filter (fun ρ => ρ.stars = S)} ≃
        ({i : Fin n // i ∉ S} → Bool) :=
      { toFun := fun ⟨ρ, _⟩ ⟨i, _⟩ => (ρ i).getD false
        invFun := fun f =>
          ⟨fun i => if hi : i ∈ S then none else some (f ⟨i, hi⟩), by
            have hstars :
                Restriction.stars (fun i => if hi : i ∈ S then none else some (f ⟨i, hi⟩)) = S := by
              ext j
              by_cases hj : j ∈ S <;> simp [Restriction.stars, hj]
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by rw [Restriction.starCount, hstars, hcardS]⟩, hstars⟩⟩
        left_inv := by
          intro ⟨ρ, hρ⟩
          apply Subtype.ext
          funext i
          have hstars : ρ.stars = S := (Finset.mem_filter.mp hρ).2
          by_cases hi : i ∈ S
          · have hnone : ρ i = none := by
              have : i ∈ ρ.stars := hstars ▸ hi
              exact Restriction.mem_stars_iff.mp this
            simp [hi, hnone]
          · have hne : ρ i ≠ none := by
              intro hnone
              have : i ∈ ρ.stars := Restriction.mem_stars_iff.mpr hnone
              exact hi (hstars ▸ this)
            cases hρi : ρ i with
            | none => exact absurd hρi hne
            | some b => simp [hi, hρi]
        right_inv := by
          intro f
          funext ⟨i, hi⟩
          simp [hi] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
    have hcomp : Fintype.card {i : Fin n // i ∉ S} = n - s := by
      have h1 : Fintype.card {i : Fin n // i ∉ S} = (Finset.univ \ S).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
            invFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_sdiff.mp hi).2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcardS]
    rw [hcomp]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

/-- A Boolean literal on `n` variables: variable `var` with polarity `pos` (`true` for positive
`x_i`, `false` for negated `¬x_i`). -/
structure Literal (n : ℕ) where
  var : Fin n
  pos : Bool
  deriving DecidableEq, Repr

namespace Literal

/-- Evaluate a literal `ℓ` on a total assignment `x`. -/
def eval {n : ℕ} (ℓ : Literal n) (x : Fin n → Bool) : Bool :=
  x ℓ.var == ℓ.pos

/-- Apply restriction `ρ` to literal `ℓ`: `some true` if satisfied, `some false` if falsified,
and `none` if the variable remains unset. -/
def applyRestriction {n : ℕ} (ℓ : Literal n) (ρ : Restriction n) : Option Bool :=
  (ρ ℓ.var).map (fun b => b == ℓ.pos)

/-- Whether literal `ℓ` is satisfied by restriction `ρ`. -/
def isSat {n : ℕ} (ℓ : Literal n) (ρ : Restriction n) : Bool :=
  ρ ℓ.var == some ℓ.pos

/-- Whether literal `ℓ` is falsified by restriction `ρ`. -/
def isFalsified {n : ℕ} (ℓ : Literal n) (ρ : Restriction n) : Bool :=
  ρ ℓ.var == some (!ℓ.pos)

/-- Whether the variable of literal `ℓ` is unset (`none`) under restriction `ρ`. -/
def isUnset {n : ℕ} (ℓ : Literal n) (ρ : Restriction n) : Bool :=
  (ρ ℓ.var).isNone

lemma isFalsified_of_extends {n : ℕ} {ℓ : Literal n} {ρ' ρ : Restriction n}
    (hext : ρ'.Extends ρ) (hf : ℓ.isFalsified ρ = true) : ℓ.isFalsified ρ' = true := by
  simp only [isFalsified, beq_iff_eq] at hf ⊢
  exact hext ℓ.var (!ℓ.pos) hf

lemma isSat_of_extends {n : ℕ} {ℓ : Literal n} {ρ' ρ : Restriction n}
    (hext : ρ'.Extends ρ) (hs : ℓ.isSat ρ = true) : ℓ.isSat ρ' = true := by
  simp only [isSat, beq_iff_eq] at hs ⊢
  exact hext ℓ.var ℓ.pos hs

lemma eval_extend_of_isFalsified {n : ℕ} {ℓ : Literal n} {ρ : Restriction n}
    (hf : ℓ.isFalsified ρ = true) (x : Fin n → Bool) : ℓ.eval (ρ.extend x) = false := by
  simp only [isFalsified, beq_iff_eq] at hf
  simp [eval, Restriction.extend, hf]

lemma eval_extend_of_isSat {n : ℕ} {ℓ : Literal n} {ρ : Restriction n}
    (hs : ℓ.isSat ρ = true) (x : Fin n → Bool) : ℓ.eval (ρ.extend x) = true := by
  simp only [isSat, beq_iff_eq] at hs
  simp [eval, Restriction.extend, hs]

lemma isSat_of_not_falsified_of_not_unset {n : ℕ} {ℓ : Literal n} {ρ : Restriction n}
    (hf : ℓ.isFalsified ρ = false) (hu : ℓ.isUnset ρ = false) : ℓ.isSat ρ = true := by
  cases h : ρ ℓ.var with
  | none => simp [isUnset, h] at hu
  | some b =>
    cases hb : ℓ.pos <;> cases b <;> simp [isFalsified, isSat, h, hb] at hf ⊢

end Literal

/-- A term (conjunction of literals) on `n` variables. -/
abbrev Term (n : ℕ) := List (Literal n)

namespace Term

/-- A term is clean (`NodupVars`) if every variable occurs at most once. -/
def NodupVars {n : ℕ} (T : Term n) : Prop :=
  (T.map Literal.var).Nodup

/-- Evaluate a term (conjunction) on a total assignment `x`. -/
def eval {n : ℕ} (T : Term n) (x : Fin n → Bool) : Bool :=
  T.all (fun ℓ => ℓ.eval x)

/-- Whether a term is falsified by restriction `ρ` (at least one literal is falsified). -/
def isFalsified {n : ℕ} (T : Term n) (ρ : Restriction n) : Bool :=
  T.any (fun ℓ => ℓ.isFalsified ρ)

/-- Whether a term is satisfied by restriction `ρ` (all literals are satisfied). -/
def isSat {n : ℕ} (T : Term n) (ρ : Restriction n) : Bool :=
  T.all (fun ℓ => ℓ.isSat ρ)

/-- The list of literals in `T` whose variables are unset under `ρ`. -/
def unsetLits {n : ℕ} (T : Term n) (ρ : Restriction n) : List (Literal n) :=
  T.filter (fun ℓ => ℓ.isUnset ρ)

lemma isFalsified_of_extends {n : ℕ} {T : Term n} {ρ' ρ : Restriction n}
    (hext : ρ'.Extends ρ) (hf : T.isFalsified ρ = true) : T.isFalsified ρ' = true := by
  simp only [isFalsified, List.any_eq_true] at hf ⊢
  rcases hf with ⟨ℓ, hℓ, hfl⟩
  exact ⟨ℓ, hℓ, Literal.isFalsified_of_extends hext hfl⟩

lemma eval_extend_of_isFalsified {n : ℕ} {T : Term n} {ρ : Restriction n}
    (hf : T.isFalsified ρ = true) (x : Fin n → Bool) : T.eval (ρ.extend x) = false := by
  simp only [isFalsified, List.any_eq_true] at hf
  rcases hf with ⟨ℓ, hℓ, hfl⟩
  simp only [eval, List.all_eq_false]
  exact ⟨ℓ, hℓ, by simp [Literal.eval_extend_of_isFalsified hfl x]⟩

lemma eval_extend_of_isSat {n : ℕ} {T : Term n} {ρ : Restriction n}
    (hs : T.isSat ρ = true) (x : Fin n → Bool) : T.eval (ρ.extend x) = true := by
  simp only [isSat, List.all_eq_true] at hs
  simp only [eval, List.all_eq_true]
  intro ℓ hℓ
  exact Literal.eval_extend_of_isSat (hs ℓ hℓ) x

lemma isSat_of_not_falsified_of_unsetLits_nil {n : ℕ} {T : Term n} {ρ : Restriction n}
    (hf : T.isFalsified ρ = false) (hu : T.unsetLits ρ = []) : T.isSat ρ = true := by
  simp only [isSat, List.all_eq_true]
  intro ℓ hℓ
  have hfl : ℓ.isFalsified ρ = false := by
    by_contra h
    have htrue : ℓ.isFalsified ρ = true := by cases h' : ℓ.isFalsified ρ <;> simp_all
    have : T.isFalsified ρ = true := List.any_eq_true.mpr ⟨ℓ, hℓ, htrue⟩
    simp [hf] at this
  have hul : ℓ.isUnset ρ = false := by
    by_contra h
    have htrue : ℓ.isUnset ρ = true := by cases h' : ℓ.isUnset ρ <;> simp_all
    have hmem : ℓ ∈ T.unsetLits ρ := List.mem_filter.mpr ⟨hℓ, htrue⟩
    simp [hu] at hmem
  exact Literal.isSat_of_not_falsified_of_not_unset hfl hul

lemma nodupVars_unsetLits {n : ℕ} {T : Term n} (hnd : T.NodupVars) (ρ : Restriction n) :
    ((T.unsetLits ρ).map Literal.var).Nodup := by
  exact hnd.sublist ((List.filter_sublist).map Literal.var)

lemma unset_of_mem_unsetLits {n : ℕ} {T : Term n} {ρ : Restriction n} {ℓ : Literal n}
    (h : ℓ ∈ T.unsetLits ρ) : ρ ℓ.var = none := by
  have h1 := (List.mem_filter.mp h).2
  cases hρ : ρ ℓ.var with
  | none => rfl
  | some b => simp [Literal.isUnset, hρ] at h1

end Term

/-- A DNF formula (disjunction of terms) on `n` variables. -/
abbrev DNF (n : ℕ) := List (Term n)

namespace DNF

/-- A DNF `F` is a clean `w`-DNF if every term has width at most `w` and no duplicate variables. -/
def IsWidth {n : ℕ} (w : ℕ) (F : DNF n) : Prop :=
  ∀ T ∈ F, T.length ≤ w ∧ T.NodupVars

/-- Evaluate a DNF formula on a total assignment `x`. -/
def eval {n : ℕ} (F : DNF n) (x : Fin n → Bool) : Bool :=
  F.any (fun T => T.eval x)

/-- The first term of `F` not falsified by restriction `ρ`, if one exists. -/
def firstNonFalsified {n : ℕ} (F : DNF n) (ρ : Restriction n) : Option (Term n) :=
  F.find? (fun T => !T.isFalsified ρ)

lemma eval_extend_of_firstNonFalsified_none {n : ℕ} {F : DNF n} {ρ : Restriction n}
    (h : F.firstNonFalsified ρ = none) (x : Fin n → Bool) :
    F.eval (ρ.extend x) = false := by
  simp only [firstNonFalsified, List.find?_eq_none] at h
  simp only [eval, List.any_eq_false]
  intro T hT
  have hnot := h T hT
  have htrue : T.isFalsified ρ = true := by
    cases hf : T.isFalsified ρ <;> simp_all
  simp [Term.eval_extend_of_isFalsified htrue x]

lemma firstNonFalsified_eq_some_iff {n : ℕ} {F : DNF n} {ρ : Restriction n} {T : Term n} :
    F.firstNonFalsified ρ = some T ↔
      ∃ F₁ F₂, F = F₁ ++ T :: F₂ ∧ (∀ T' ∈ F₁, T'.isFalsified ρ = true) ∧
        T.isFalsified ρ = false := by
  induction F with
  | nil =>
    simp [firstNonFalsified]
  | cons hd tl ih =>
    simp only [firstNonFalsified, List.find?_cons]
    cases hhd : hd.isFalsified ρ with
    | false =>
      simp only [Bool.not_false, Option.some.injEq]
      constructor
      · intro heq
        subst heq
        exact ⟨[], tl, rfl, by simp, hhd⟩
      · rintro ⟨F₁, F₂, hF, hF₁, hT⟩
        cases F₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hF
          exact hF.1
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at hF
          have hfa := hF₁ a (List.mem_cons_self ..)
          rw [← hF.1, hhd] at hfa
          cases hfa
    | true =>
      simp only [Bool.not_true]
      rw [← firstNonFalsified, ih]
      constructor
      · rintro ⟨F₁, F₂, htl, hF₁, hT⟩
        refine ⟨hd :: F₁, F₂, by simp [htl], ?_, hT⟩
        intro T' hT'
        rcases List.mem_cons.mp hT' with rfl | hmem
        · exact hhd
        · exact hF₁ T' hmem
      · rintro ⟨F₁, F₂, hF, hF₁, hT⟩
        cases F₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hF
          rw [← hF.1, hhd] at hT
          cases hT
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at hF
          refine ⟨as, F₂, hF.2, ?_, hT⟩
          intro T' hT'
          exact hF₁ T' (List.mem_cons_of_mem a hT')

/-- Key monotonicity property for Razborov's decoder: if `T` is the first term of `F` not
falsified by `ρ`, `ρ'` extends `ρ`, and `T` is still not falsified by `ρ'`, then `T` remains the
first term of `F` not falsified by `ρ'`. -/
lemma firstNonFalsified_eq_of_extends {n : ℕ} {F : DNF n} {ρ ρ' : Restriction n} {T : Term n}
    (h : F.firstNonFalsified ρ = some T) (hext : ρ'.Extends ρ)
    (hT : T.isFalsified ρ' = false) : F.firstNonFalsified ρ' = some T := by
  rw [firstNonFalsified_eq_some_iff] at h ⊢
  rcases h with ⟨F₁, F₂, hF, hF₁, _⟩
  exact ⟨F₁, F₂, hF, fun T' hT' => Term.isFalsified_of_extends hext (hF₁ T' hT'), hT⟩

end DNF

/-- A binary decision tree querying variables in `Fin n`. -/
inductive DecisionTree (n : ℕ) where
  | leaf (b : Bool) : DecisionTree n
  | branch (v : Fin n) (t0 t1 : DecisionTree n) : DecisionTree n
  deriving DecidableEq, Repr

namespace DecisionTree

/-- Evaluate a decision tree on an input `x : Fin n → Bool`. -/
def eval {n : ℕ} : DecisionTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .branch v t0 t1, x => if x v then t1.eval x else t0.eval x

/-- The depth (maximum root-to-leaf path length) of a decision tree. -/
def depth {n : ℕ} : DecisionTree n → ℕ
  | .leaf _ => 0
  | .branch _ t0 t1 => 1 + max t0.depth t1.depth

/-- A decision tree `T` computes a Boolean function `f` if `T.eval x = f x` for all `x`. -/
def Computes {n : ℕ} (T : DecisionTree n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, T.eval x = f x

end DecisionTree

/-! ## Section 2: Canonical Decision Tree (Razborov 1995 / Beame 1994) -/

/-- Auxiliary builder for the canonical decision tree: `pending` holds the remaining literals of the
currently active term to branch on; when `pending = []`, the next non-falsified term of `F` is
selected. Terminates lexicographically on `(ρ.starCount, pending.length)`. -/
def canonicalDTGo {n : ℕ} (F : DNF n) (pending : List (Literal n)) (ρ : Restriction n) :
    DecisionTree n :=
  match pending with
  | ℓ :: rest =>
    match hρ : ρ ℓ.var with
    | none =>
      have _h0 : (ρ.set ℓ.var false).starCount < ρ.starCount :=
        Restriction.starCount_set_lt_of_none hρ false
      have _h1 : (ρ.set ℓ.var true).starCount < ρ.starCount :=
        Restriction.starCount_set_lt_of_none hρ true
      .branch ℓ.var (canonicalDTGo F rest (ρ.set ℓ.var false))
        (canonicalDTGo F rest (ρ.set ℓ.var true))
    | some _ =>
      canonicalDTGo F rest ρ
  | [] =>
    match F.firstNonFalsified ρ with
    | none => .leaf false
    | some T =>
      match hu : T.unsetLits ρ with
      | [] => .leaf true
      | ℓ :: rest =>
        have hρ : ρ ℓ.var = none :=
          Term.unset_of_mem_unsetLits (hu ▸ List.mem_cons_self ..)
        have _h0 : (ρ.set ℓ.var false).starCount < ρ.starCount :=
          Restriction.starCount_set_lt_of_none hρ false
        have _h1 : (ρ.set ℓ.var true).starCount < ρ.starCount :=
          Restriction.starCount_set_lt_of_none hρ true
        .branch ℓ.var (canonicalDTGo F rest (ρ.set ℓ.var false))
          (canonicalDTGo F rest (ρ.set ℓ.var true))
termination_by (ρ.starCount, pending.length)

/-- Razborov's / Beame's canonical decision tree for a DNF `F` under restriction `ρ`. -/
def canonicalDT {n : ℕ} (F : DNF n) (ρ : Restriction n) : DecisionTree n :=
  canonicalDTGo F [] ρ

private lemma canonicalDTGo_cons_none {n : ℕ} (F : DNF n) (ℓ : Literal n)
    (rest : List (Literal n)) (ρ : Restriction n) (hρ : ρ ℓ.var = none) :
    canonicalDTGo F (ℓ :: rest) ρ =
      .branch ℓ.var (canonicalDTGo F rest (ρ.set ℓ.var false))
        (canonicalDTGo F rest (ρ.set ℓ.var true)) := by
  conv_lhs => unfold canonicalDTGo
  dsimp only
  split
  · rfl
  · rename_i b hb
    rw [hρ] at hb
    cases hb

private lemma canonicalDTGo_cons_some {n : ℕ} (F : DNF n) (ℓ : Literal n)
    (rest : List (Literal n)) (ρ : Restriction n) {b : Bool} (hρ : ρ ℓ.var = some b) :
    canonicalDTGo F (ℓ :: rest) ρ = canonicalDTGo F rest ρ := by
  conv_lhs => unfold canonicalDTGo
  dsimp only
  split
  · rename_i hnone
    rw [hρ] at hnone
    cases hnone
  · rfl

private lemma canonicalDTGo_nil_none {n : ℕ} (F : DNF n) (ρ : Restriction n)
    (hfind : F.firstNonFalsified ρ = none) :
    canonicalDTGo F [] ρ = .leaf false := by
  conv_lhs => unfold canonicalDTGo
  simp [hfind]

private lemma canonicalDTGo_nil_some_nil {n : ℕ} (F : DNF n) (ρ : Restriction n) {T : Term n}
    (hfind : F.firstNonFalsified ρ = some T) (hu : T.unsetLits ρ = []) :
    canonicalDTGo F [] ρ = .leaf true := by
  conv_lhs => unfold canonicalDTGo
  dsimp only
  rw [hfind]
  dsimp only
  split
  · rfl
  · rename_i ℓ rest heq
    rw [hu] at heq
    cases heq

private lemma canonicalDTGo_nil_some_cons {n : ℕ} (F : DNF n) (ρ : Restriction n) {T : Term n}
    {ℓ : Literal n} {rest : List (Literal n)}
    (hfind : F.firstNonFalsified ρ = some T) (hu : T.unsetLits ρ = ℓ :: rest) :
    canonicalDTGo F [] ρ =
      .branch ℓ.var (canonicalDTGo F rest (ρ.set ℓ.var false))
        (canonicalDTGo F rest (ρ.set ℓ.var true)) := by
  conv_lhs => unfold canonicalDTGo
  dsimp only
  rw [hfind]
  dsimp only
  split
  · rename_i heq
    rw [hu] at heq
    cases heq
  · rename_i ℓ' rest' heq
    rw [hu] at heq
    cases heq
    rfl

lemma canonicalDTGo_correct {n : ℕ} (F : DNF n) (pending : List (Literal n))
    (ρ : Restriction n) (x : Fin n → Bool) :
    (canonicalDTGo F pending ρ).eval x = F.eval (ρ.extend x) := by
  cases pending with
  | cons ℓ rest =>
    cases hρ : ρ ℓ.var with
    | none =>
      have _h0 : (ρ.set ℓ.var false).starCount < ρ.starCount :=
        Restriction.starCount_set_lt_of_none hρ false
      have _h1 : (ρ.set ℓ.var true).starCount < ρ.starCount :=
        Restriction.starCount_set_lt_of_none hρ true
      rw [canonicalDTGo_cons_none F ℓ rest ρ hρ]
      simp only [DecisionTree.eval]
      cases hx : x ℓ.var with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [canonicalDTGo_correct F rest (ρ.set ℓ.var false) x,
          Restriction.extend_set_eq_of_eq hρ hx]
      | true =>
        simp only [↓reduceIte]
        rw [canonicalDTGo_correct F rest (ρ.set ℓ.var true) x,
          Restriction.extend_set_eq_of_eq hρ hx]
    | some b =>
      rw [canonicalDTGo_cons_some F ℓ rest ρ hρ]
      exact canonicalDTGo_correct F rest ρ x
  | nil =>
    cases hfind : F.firstNonFalsified ρ with
    | none =>
      rw [canonicalDTGo_nil_none F ρ hfind]
      simp only [DecisionTree.eval]
      exact (DNF.eval_extend_of_firstNonFalsified_none hfind x).symm
    | some T =>
      have hTspec := DNF.firstNonFalsified_eq_some_iff.mp hfind
      rcases hTspec with ⟨F₁, F₂, hF, _, hTnotf⟩
      have hTmem : T ∈ F := by rw [hF]; simp
      cases hu : T.unsetLits ρ with
      | nil =>
        rw [canonicalDTGo_nil_some_nil F ρ hfind hu]
        simp only [DecisionTree.eval]
        have hsat : T.isSat ρ = true :=
          Term.isSat_of_not_falsified_of_unsetLits_nil hTnotf hu
        have heval : T.eval (ρ.extend x) = true := Term.eval_extend_of_isSat hsat x
        symm
        exact List.any_eq_true.mpr ⟨T, hTmem, heval⟩
      | cons ℓ rest =>
        have hρ : ρ ℓ.var = none :=
          Term.unset_of_mem_unsetLits (hu ▸ List.mem_cons_self ..)
        have _h0 : (ρ.set ℓ.var false).starCount < ρ.starCount :=
          Restriction.starCount_set_lt_of_none hρ false
        have _h1 : (ρ.set ℓ.var true).starCount < ρ.starCount :=
          Restriction.starCount_set_lt_of_none hρ true
        rw [canonicalDTGo_nil_some_cons F ρ hfind hu]
        simp only [DecisionTree.eval]
        cases hx : x ℓ.var with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [canonicalDTGo_correct F rest (ρ.set ℓ.var false) x,
            Restriction.extend_set_eq_of_eq hρ hx]
        | true =>
          simp only [↓reduceIte]
          rw [canonicalDTGo_correct F rest (ρ.set ℓ.var true) x,
            Restriction.extend_set_eq_of_eq hρ hx]
termination_by (ρ.starCount, pending.length)

/-- Correctness of the canonical decision tree: on every input `x`, it computes `F(ρ ∘ x)`. -/
theorem canonicalDT_correct {n : ℕ} (F : DNF n) (ρ : Restriction n) (x : Fin n → Bool) :
    (canonicalDT F ρ).eval x = F.eval (ρ.extend x) :=
  canonicalDTGo_correct F [] ρ x

lemma canonicalDTGo_depth_le_starCount {n : ℕ} (F : DNF n) (pending : List (Literal n))
    (ρ : Restriction n) : (canonicalDTGo F pending ρ).depth ≤ ρ.starCount := by
  cases pending with
  | cons ℓ rest =>
    cases hρ : ρ ℓ.var with
    | none =>
      have _h0 : (ρ.set ℓ.var false).starCount < ρ.starCount :=
        Restriction.starCount_set_lt_of_none hρ false
      have _h1 : (ρ.set ℓ.var true).starCount < ρ.starCount :=
        Restriction.starCount_set_lt_of_none hρ true
      rw [canonicalDTGo_cons_none F ℓ rest ρ hρ]
      have ih0 := canonicalDTGo_depth_le_starCount F rest (ρ.set ℓ.var false)
      have ih1 := canonicalDTGo_depth_le_starCount F rest (ρ.set ℓ.var true)
      rw [Restriction.starCount_set_of_none hρ false] at ih0
      rw [Restriction.starCount_set_of_none hρ true] at ih1
      have hpos : 0 < ρ.starCount := Finset.card_pos.mpr ⟨ℓ.var, Restriction.mem_stars_iff.mpr hρ⟩
      simp only [DecisionTree.depth]
      omega
    | some b =>
      rw [canonicalDTGo_cons_some F ℓ rest ρ hρ]
      exact canonicalDTGo_depth_le_starCount F rest ρ
  | nil =>
    cases hfind : F.firstNonFalsified ρ with
    | none =>
      rw [canonicalDTGo_nil_none F ρ hfind]
      simp [DecisionTree.depth]
    | some T =>
      cases hu : T.unsetLits ρ with
      | nil =>
        rw [canonicalDTGo_nil_some_nil F ρ hfind hu]
        simp [DecisionTree.depth]
      | cons ℓ rest =>
        have hρ : ρ ℓ.var = none :=
          Term.unset_of_mem_unsetLits (hu ▸ List.mem_cons_self ..)
        have _h0 : (ρ.set ℓ.var false).starCount < ρ.starCount :=
          Restriction.starCount_set_lt_of_none hρ false
        have _h1 : (ρ.set ℓ.var true).starCount < ρ.starCount :=
          Restriction.starCount_set_lt_of_none hρ true
        rw [canonicalDTGo_nil_some_cons F ρ hfind hu]
        have ih0 := canonicalDTGo_depth_le_starCount F rest (ρ.set ℓ.var false)
        have ih1 := canonicalDTGo_depth_le_starCount F rest (ρ.set ℓ.var true)
        rw [Restriction.starCount_set_of_none hρ false] at ih0
        rw [Restriction.starCount_set_of_none hρ true] at ih1
        have hpos : 0 < ρ.starCount :=
          Finset.card_pos.mpr ⟨ℓ.var, Restriction.mem_stars_iff.mpr hρ⟩
        simp only [DecisionTree.depth]
        omega
termination_by (ρ.starCount, pending.length)

/-- The canonical decision tree never has depth exceeding the number of free variables of `ρ`. -/
theorem canonicalDT_depth_le_starCount {n : ℕ} (F : DNF n) (ρ : Restriction n) :
    (canonicalDT F ρ).depth ≤ ρ.starCount :=
  canonicalDTGo_depth_le_starCount F [] ρ

/-! ## Section 3: Razborov's Bijective Encoding Proof of Håstad's Switching Lemma -/

/-- The set of "bad" restrictions with `s` stars for which `canonicalDT F ρ` has depth ≥ `d`. -/
def badRestrictions {n : ℕ} (F : DNF n) (s d : ℕ) : Finset (Restriction n) :=
  (restrictionsWithStars n s).filter (fun ρ => d ≤ (canonicalDT F ρ).depth)

/-- If `s < d`, no restriction with `s` stars can have canonical decision tree depth ≥ `d`. -/
theorem badRestrictions_eq_empty_of_lt {n : ℕ} (F : DNF n) {s d : ℕ} (h : s < d) :
    badRestrictions F s d = ∅ := by
  ext ρ
  simp only [badRestrictions, restrictionsWithStars, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and, not_le]
  intro hstar
  have hle := canonicalDT_depth_le_starCount F ρ
  omega

/-- One step of Razborov's encoding advice:
- `litIdx`: position of the queried literal inside the active term of width ≤ `w`;
- `branchBit`: the branch direction (`false`/`true`) followed along the deep path;
- `isBlockEnd`: whether this is the final queried literal of the current term block. -/
structure AdviceStep (w : ℕ) where
  litIdx : Fin w
  branchBit : Bool
  isBlockEnd : Bool
  deriving DecidableEq, Repr

instance (w : ℕ) : Fintype (AdviceStep w) :=
  Fintype.ofEquiv (Fin w × Bool × Bool)
    { toFun := fun ⟨i, b, e⟩ => ⟨i, b, e⟩
      invFun := fun s => ⟨s.litIdx, s.branchBit, s.isBlockEnd⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

lemma card_adviceStep (w : ℕ) : Fintype.card (AdviceStep w) = 4 * w := by
  have e : AdviceStep w ≃ Fin w × Bool × Bool :=
    { toFun := fun s => ⟨s.litIdx, s.branchBit, s.isBlockEnd⟩
      invFun := fun ⟨i, b, e⟩ => ⟨i, b, e⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

/-- Razborov's decoder: given the active term (or `none` at a block boundary), the current
restriction `ρ`, and the remaining advice steps, it walks forward updating queried variables to
their path branch values and unwinds backward unsetting all queried variables to `*`. -/
def decodeAux {n w : ℕ} (F : DNF n) :
    Option (Term n) → Restriction n → List (AdviceStep w) → Restriction n
  | _, ρ, [] => ρ
  | curTerm, ρ, step :: rest =>
    match curTerm.orElse (fun _ => F.firstNonFalsified ρ) with
    | none => ρ
    | some T =>
      match T[step.litIdx.val]? with
      | none => ρ
      | some ℓ =>
        let ρ₁ := ρ.set ℓ.var step.branchBit
        let nextTerm := if step.isBlockEnd then none else some T
        (decodeAux F nextTerm ρ₁ rest).unset ℓ.var

/-- Apply a list of `(variable, value)` assignments sequentially to a restriction. -/
private def setList {n : ℕ} (ρ : Restriction n) (pairs : List (Fin n × Bool)) : Restriction n :=
  pairs.foldl (fun r p => r.set p.1 p.2) ρ

/-- Unset a list of variables in a restriction (right-to-left). -/
private def unsetList {n : ℕ} (ρ : Restriction n) (vars : List (Fin n)) : Restriction n :=
  vars.foldr (fun v r => r.unset v) ρ

private lemma setList_nil {n : ℕ} (ρ : Restriction n) : setList ρ [] = ρ := rfl

private lemma setList_cons {n : ℕ} (ρ : Restriction n) (p : Fin n × Bool)
    (ps : List (Fin n × Bool)) :
    setList ρ (p :: ps) = setList (ρ.set p.1 p.2) ps := rfl

private lemma unsetList_nil {n : ℕ} (ρ : Restriction n) : unsetList ρ [] = ρ := rfl

private lemma unsetList_cons {n : ℕ} (ρ : Restriction n) (v : Fin n) (vs : List (Fin n)) :
    unsetList ρ (v :: vs) = (unsetList ρ vs).unset v := rfl

private lemma setList_of_not_mem {n : ℕ} (ρ : Restriction n) (pairs : List (Fin n × Bool))
    {i : Fin n} (hi : i ∉ pairs.map Prod.fst) : setList ρ pairs i = ρ i := by
  induction pairs generalizing ρ with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    rw [setList_cons, ih (ρ.set p.1 p.2) hi.2, Restriction.set_of_ne ρ hi.1]

private lemma setList_mem_of_nodup {n : ℕ} (ρ : Restriction n) (pairs : List (Fin n × Bool))
    (hnd : (pairs.map Prod.fst).Nodup) {v : Fin n} {b : Bool} (hmem : (v, b) ∈ pairs) :
    setList ρ pairs v = some b := by
  induction pairs generalizing ρ with
  | nil => cases hmem
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htail
    · rw [setList_cons, setList_of_not_mem _ ps hnd.1, Restriction.set_same]
    · exact ih (ρ.set p.1 p.2) hnd.2 htail

private lemma setList_extends_of_none {n : ℕ} (ρ : Restriction n) (pairs : List (Fin n × Bool))
    (hnone : ∀ p ∈ pairs, ρ p.1 = none) : (setList ρ pairs).Extends ρ := by
  intro i c hi
  have hnotmem : i ∉ pairs.map Prod.fst := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
    have := hnone p hp
    simp [this] at hi
  rw [setList_of_not_mem ρ pairs hnotmem, hi]

private lemma starCount_setList_of_none {n : ℕ} (ρ : Restriction n) (pairs : List (Fin n × Bool))
    (hnd : (pairs.map Prod.fst).Nodup) (hnone : ∀ p ∈ pairs, ρ p.1 = none) :
    (setList ρ pairs).starCount = ρ.starCount - pairs.length := by
  induction pairs generalizing ρ with
  | nil => simp [setList]
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hp : ρ p.1 = none := hnone p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, (ρ.set p.1 p.2) q.1 = none := by
      intro q hq
      have hne : q.1 ≠ p.1 := by
        intro heq
        apply hnd.1
        exact List.mem_map.mpr ⟨q, hq, heq⟩
      rw [Restriction.set_of_ne ρ hne, hnone q (List.mem_cons_of_mem p hq)]
    rw [setList_cons, ih (ρ.set p.1 p.2) hnd.2 hps, Restriction.starCount_set_of_none hp]
    simp only [List.length_cons]
    omega

private lemma stars_setList_of_isSome {n : ℕ} (ρ : Restriction n) (pairs : List (Fin n × Bool))
    (hsome : ∀ p ∈ pairs, ∃ c, ρ p.1 = some c) :
    (setList ρ pairs).stars = ρ.stars := by
  induction pairs generalizing ρ with
  | nil => rfl
  | cons p ps ih =>
    rcases hsome p (List.mem_cons_self ..) with ⟨c, hc⟩
    have hps : ∀ q ∈ ps, ∃ c', (ρ.set p.1 p.2) q.1 = some c' := by
      intro q hq
      by_cases hqeq : q.1 = p.1
      · exact ⟨p.2, by rw [hqeq, Restriction.set_same]⟩
      · rcases hsome q (List.mem_cons_of_mem p hq) with ⟨c', hc'⟩
        exact ⟨c', by rw [Restriction.set_of_ne ρ hqeq, hc']⟩
    rw [setList_cons, ih (ρ.set p.1 p.2) hps, Restriction.stars_set_of_isSome hc]

private lemma unsetList_apply {n : ℕ} (ρ : Restriction n) (vars : List (Fin n)) (i : Fin n) :
    unsetList ρ vars i = if i ∈ vars then none else ρ i := by
  induction vars with
  | nil => simp [unsetList]
  | cons v vs ih =>
    by_cases hi : i = v
    · subst hi
      simp [unsetList_cons]
    · simp [unsetList_cons, Restriction.unset_of_ne _ hi, hi, ih]

private lemma unsetList_setList_eq_of_none {n : ℕ} (ρ : Restriction n)
    (pairs : List (Fin n × Bool)) (hnone : ∀ p ∈ pairs, ρ p.1 = none) :
    unsetList (setList ρ pairs) (pairs.map Prod.fst) = ρ := by
  funext i
  rw [unsetList_apply]
  by_cases hi : i ∈ pairs.map Prod.fst
  · simp only [hi, ↓reduceIte]
    rcases List.mem_map.mp hi with ⟨p, hp, rfl⟩
    exact (hnone p hp).symm
  · simp only [hi, ↓reduceIte]
    exact setList_of_not_mem ρ pairs hi

private lemma exists_branchBits_of_depth_ge {n : ℕ} (F : DNF n) :
    ∀ (u : List (Literal n)) (ρ : Restriction n) (d : ℕ),
      (u.map Literal.var).Nodup →
      (∀ ℓ ∈ u, ρ ℓ.var = none) →
      d ≤ (canonicalDTGo F u ρ).depth →
      ∃ bs : List Bool, bs.length = u.length ∧
        d - u.length ≤ (canonicalDT F (setList ρ ((u.map Literal.var).zip bs))).depth
  | [], ρ, d, _, _, hd => ⟨[], rfl, by simpa [canonicalDT, setList] using hd⟩
  | ℓ :: rest, ρ, d, hnd, hnone, hd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hℓ : ρ ℓ.var = none := hnone ℓ (List.mem_cons_self ..)
    have hunfold := canonicalDTGo_cons_none F ℓ rest ρ hℓ
    rw [hunfold, DecisionTree.depth] at hd
    have hstep : ∃ b : Bool, d - 1 ≤ (canonicalDTGo F rest (ρ.set ℓ.var b)).depth := by
      by_cases hcmp :
          (canonicalDTGo F rest (ρ.set ℓ.var false)).depth ≤
            (canonicalDTGo F rest (ρ.set ℓ.var true)).depth
      · exact ⟨true, by omega⟩
      · exact ⟨false, by omega⟩
    rcases hstep with ⟨b, hb⟩
    have hnone' : ∀ ℓ' ∈ rest, (ρ.set ℓ.var b) ℓ'.var = none := by
      intro ℓ' hℓ'
      have hne : ℓ'.var ≠ ℓ.var := by
        intro heq
        exact hnd.1 (List.mem_map.mpr ⟨ℓ', hℓ', heq⟩)
      rw [Restriction.set_of_ne ρ hne, hnone ℓ' (List.mem_cons_of_mem ℓ hℓ')]
    rcases exists_branchBits_of_depth_ge F rest (ρ.set ℓ.var b) (d - 1) hnd.2 hnone' hb with
      ⟨bs, hlen, hdepth⟩
    refine ⟨b :: bs, by simp [hlen], ?_⟩
    have hsub : d - (ℓ :: rest).length = (d - 1) - rest.length := by
      simp only [List.length_cons]
      omega
    rw [hsub]
    simpa [List.map_cons, List.zip_cons_cons, setList_cons] using hdepth

private lemma canonicalDT_eq_go_unsetLits {n : ℕ} (F : DNF n) (ρ : Restriction n)
    {T : Term n} (hfind : F.firstNonFalsified ρ = some T) (hne : T.unsetLits ρ ≠ []) :
    canonicalDT F ρ = canonicalDTGo F (T.unsetLits ρ) ρ := by
  cases hu : T.unsetLits ρ with
  | nil => exact absurd hu hne
  | cons ℓ rest =>
    have hρ : ρ ℓ.var = none := Term.unset_of_mem_unsetLits (hu ▸ List.mem_cons_self ..)
    rw [canonicalDT, canonicalDTGo_nil_some_cons F ρ hfind hu,
      canonicalDTGo_cons_none F ℓ rest ρ hρ]

/-- Construct the list of `AdviceStep w` entries for a single block `(u, bs)` of literals of `T`,
marking `isBlockEnd = true` on the final step of the block. -/
private lemma exists_blockSteps {n w : ℕ} (F : DNF n) (T : Term n) (hTw : T.length ≤ w) :
    ∀ (u : List (Literal n)) (bs : List Bool),
      u ≠ [] →
      bs.length = u.length →
      (∀ ℓ ∈ u, ℓ ∈ T) →
      ∃ steps : List (AdviceStep w),
        steps.length = u.length ∧
        steps ≠ [] ∧
        ∀ (ρ_cur : Restriction n) (rest : List (AdviceStep w)),
          decodeAux F (some T) ρ_cur (steps ++ rest) =
            unsetList
              (decodeAux F none (setList ρ_cur ((u.map Literal.var).zip bs)) rest)
              (u.map Literal.var)
  | [], _, hne, _, _ => absurd rfl hne
  | [ℓ], bs, _, hlen, hmem => by
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      cases bs' with
      | cons _ _ => simp at hlen
      | nil =>
        have hℓT : ℓ ∈ T := hmem ℓ (List.mem_cons_self ..)
        rcases List.getElem_of_mem hℓT with ⟨idx, hidx, hget⟩
        let step : AdviceStep w := ⟨⟨idx, Nat.lt_of_lt_of_le hidx hTw⟩, b, true⟩
        refine ⟨[step], rfl, List.cons_ne_nil _ _, ?_⟩
        intro ρ_cur rest
        simp only [List.cons_append, List.nil_append, decodeAux, Option.orElse_some,
          List.getElem?_eq_getElem hidx, hget, step, ↓reduceIte, List.map_cons, List.map_nil,
          List.zip_cons_cons, List.zip_nil_right, setList_cons, setList_nil, unsetList_cons,
          unsetList_nil]
  | ℓ :: ℓ' :: restU, bs, _, hlen, hmem => by
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      have hlen' : bs'.length = (ℓ' :: restU).length := by simpa using hlen
      have hmem' : ∀ x ∈ ℓ' :: restU, x ∈ T := fun x hx => hmem x (List.mem_cons_of_mem ℓ hx)
      rcases exists_blockSteps F T hTw (ℓ' :: restU) bs' (List.cons_ne_nil _ _) hlen' hmem' with
        ⟨steps', hstepsLen, _, hstepsDec⟩
      have hℓT : ℓ ∈ T := hmem ℓ (List.mem_cons_self ..)
      rcases List.getElem_of_mem hℓT with ⟨idx, hidx, hget⟩
      let step : AdviceStep w := ⟨⟨idx, Nat.lt_of_lt_of_le hidx hTw⟩, b, false⟩
      refine ⟨step :: steps', by simp [hstepsLen], List.cons_ne_nil _ _, ?_⟩
      intro ρ_cur rest
      simp only [List.cons_append, decodeAux, Option.orElse_some,
        List.getElem?_eq_getElem hidx, hget, step, Bool.false_eq_true, ↓reduceIte]
      rw [hstepsDec (ρ_cur.set ℓ.var b) rest]
      rfl

/-- Core Razborov encoding existence theorem: every restriction `ρ` whose canonical decision tree
has depth ≥ `d` encodes into a restriction `ρ'` extending `ρ` with `ρ'.starCount = ρ.starCount - d`
together with `d` steps of advice `adv : List (AdviceStep w)` from which `decodeAux` recovers `ρ`
exactly. -/
private lemma exists_razborov_encoding {n w : ℕ} {F : DNF n} (hF : F.IsWidth w) :
    ∀ (d : ℕ) (ρ : Restriction n),
      d ≤ (canonicalDT F ρ).depth →
      ∃ (ρ' : Restriction n) (adv : List (AdviceStep w)),
        adv.length = d ∧
        ρ'.Extends ρ ∧
        ρ'.starCount = ρ.starCount - d ∧
        decodeAux F none ρ' adv = ρ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ρ hdepth
    cases d with
    | zero =>
      exact ⟨ρ, [], rfl, Restriction.Extends.refl ρ, by simp, rfl⟩
    | succ d' =>
      have hdpos : 0 < d' + 1 := Nat.succ_pos d'
      -- Since depth ≥ d' + 1 > 0, `canonicalDT F ρ` is not a leaf.
      cases hfind : F.firstNonFalsified ρ with
      | none =>
        have hleaf : canonicalDT F ρ = .leaf false := canonicalDTGo_nil_none F ρ hfind
        rw [hleaf, DecisionTree.depth] at hdepth
        omega
      | some T =>
        have hTspec := DNF.firstNonFalsified_eq_some_iff.mp hfind
        rcases hTspec with ⟨F₁, F₂, hFeq, _, hTnotf⟩
        have hTmem : T ∈ F := by rw [hFeq]; simp
        rcases hF T hTmem with ⟨hTw, hTnd⟩
        set u := T.unsetLits ρ with hu_def
        have hu_ne : u ≠ [] := by
          intro hu_nil
          have hleaf : canonicalDT F ρ = .leaf true :=
            canonicalDTGo_nil_some_nil F ρ hfind (hu_def ▸ hu_nil)
          rw [hleaf, DecisionTree.depth] at hdepth
          omega
        have hu_nd : (u.map Literal.var).Nodup := Term.nodupVars_unsetLits hTnd ρ
        have hu_none : ∀ ℓ ∈ u, ρ ℓ.var = none := fun ℓ hℓ => Term.unset_of_mem_unsetLits hℓ
        have hu_subT : ∀ ℓ ∈ u, ℓ ∈ T := fun ℓ hℓ => (List.mem_filter.mp hℓ).1
        -- Split into last block (`d' + 1 ≤ u.length`) vs full block + recursion (`u.length < d' + 1`).
        by_cases hle : d' + 1 ≤ u.length
        · -- Subcase A: last block (take the first `d' + 1` literals of `u`).
          set u_d := u.take (d' + 1) with hud_def
          have hud_len : u_d.length = d' + 1 := by
            rw [hud_def, List.length_take, Nat.min_eq_left hle]
          have hud_ne : u_d ≠ [] := by
            intro hnil
            have : u_d.length = 0 := by simp [hnil]
            omega
          have hud_sub : u_d.Sublist u := List.take_sublist (d' + 1) u
          have hud_nd : (u_d.map Literal.var).Nodup := hu_nd.sublist (hud_sub.map Literal.var)
          have hud_none : ∀ ℓ ∈ u_d, ρ ℓ.var = none := fun ℓ hℓ => hu_none ℓ (hud_sub.subset hℓ)
          have hud_subT : ∀ ℓ ∈ u_d, ℓ ∈ T := fun ℓ hℓ => hu_subT ℓ (hud_sub.subset hℓ)
          let satPairs : List (Fin n × Bool) := u_d.map (fun ℓ => (ℓ.var, ℓ.pos))
          have hsatFst : satPairs.map Prod.fst = u_d.map Literal.var := by
            simp [satPairs, List.map_map, Function.comp_def]
          have hsatLen : satPairs.length = d' + 1 := by simp [satPairs, hud_len]
          have hsatNone : ∀ p ∈ satPairs, ρ p.1 = none := by
            intro p hp
            rcases List.mem_map.mp hp with ⟨ℓ, hℓ, rfl⟩
            exact hud_none ℓ hℓ
          let ρ' := setList ρ satPairs
          have hρ'_ext : ρ'.Extends ρ := setList_extends_of_none ρ satPairs hsatNone
          have hρ'_stars : ρ'.starCount = ρ.starCount - (d' + 1) := by
            rw [← hsatLen]
            exact starCount_setList_of_none ρ satPairs (hsatFst ▸ hud_nd) hsatNone
          have hTnotf' : T.isFalsified ρ' = false := by
            simp only [Term.isFalsified, List.any_eq_false]
            intro ℓ hℓ
            cases hρℓ : ρ ℓ.var with
            | some c =>
              have hfl : ℓ.isFalsified ρ = false := by
                by_contra h
                have ht : ℓ.isFalsified ρ = true := by cases h' : ℓ.isFalsified ρ <;> simp_all
                have : T.isFalsified ρ = true := List.any_eq_true.mpr ⟨ℓ, hℓ, ht⟩
                simp [hTnotf] at this
              have hc : c = ℓ.pos := by
                cases c <;> cases hp : ℓ.pos <;> simp [Literal.isFalsified, hρℓ, hp] at hfl ⊢
              have hρ'ℓ : ρ' ℓ.var = some ℓ.pos := hρ'_ext ℓ.var ℓ.pos (hc ▸ hρℓ)
              simp [Literal.isFalsified, hρ'ℓ]
            | none =>
              by_cases hmem : ℓ.var ∈ satPairs.map Prod.fst
              · rw [hsatFst] at hmem
                rcases List.mem_map.mp hmem with ⟨ℓ', hℓ', hvar⟩
                have hℓeq : ℓ' = ℓ := by
                  have hℓ'T : ℓ' ∈ T := hud_subT ℓ' hℓ'
                  rcases List.getElem_of_mem hℓ with ⟨i, hi, rfl⟩
                  rcases List.getElem_of_mem hℓ'T with ⟨j, hj, rfl⟩
                  have hij : i = j := by
                    have hnd_get := List.nodup_iff_injective_getElem.mp hTnd
                    have hmap :
                        (fun k : Fin (T.map Literal.var).length => (T.map Literal.var)[k.val])
                          ⟨j, by simpa using hj⟩ =
                        (fun k : Fin (T.map Literal.var).length => (T.map Literal.var)[k.val])
                          ⟨i, by simpa using hi⟩ := by
                      simpa using hvar
                    have := hnd_get hmap
                    exact (Fin.mk.inj this).symm
                  subst hij
                  rfl
                subst hℓeq
                have hρ'ℓ : ρ' ℓ'.var = some ℓ'.pos :=
                  setList_mem_of_nodup ρ satPairs (hsatFst ▸ hud_nd)
                    (List.mem_map.mpr ⟨ℓ', hℓ', rfl⟩)
                simp [Literal.isFalsified, hρ'ℓ]
              · have hρ'ℓ : ρ' ℓ.var = none := by
                  dsimp only [ρ']
                  rw [setList_of_not_mem ρ satPairs hmem, hρℓ]
                simp [Literal.isFalsified, hρ'ℓ]
          have hfind' : F.firstNonFalsified ρ' = some T :=
            DNF.firstNonFalsified_eq_of_extends hfind hρ'_ext hTnotf'
          let bs : List Bool := List.replicate (d' + 1) false
          have hbsLen : bs.length = u_d.length := by simp [bs, hud_len]
          rcases exists_blockSteps F T hTw u_d bs hud_ne hbsLen hud_subT with
            ⟨steps, hstepsLen, hstepsNe, hstepsDec⟩
          refine ⟨ρ', steps, by omega, hρ'_ext, hρ'_stars, ?_⟩
          cases hsteps : steps with
          | nil => exact absurd hsteps hstepsNe
          | cons s ss =>
            have hdec1 : decodeAux F none ρ' (s :: ss) = decodeAux F (some T) ρ' (s :: ss) := by
              simp [decodeAux, hfind']
            rw [hdec1, ← hsteps]
            have hdec2 := hstepsDec ρ' []
            rw [List.append_nil] at hdec2
            rw [hdec2]
            simp only [decodeAux]
            funext i
            rw [unsetList_apply]
            by_cases hi : i ∈ u_d.map Literal.var
            · simp only [hi, ↓reduceIte]
              rcases List.mem_map.mp hi with ⟨ℓ, hℓ, rfl⟩
              exact (hud_none ℓ hℓ).symm
            · simp only [hi, ↓reduceIte]
              have hnotzip : i ∉ ((u_d.map Literal.var).zip bs).map Prod.fst := by
                have hzip : ((u_d.map Literal.var).zip bs).map Prod.fst = u_d.map Literal.var :=
                  List.map_fst_zip (by simp [hbsLen])
                rwa [hzip]
              rw [setList_of_not_mem ρ' _ hnotzip]
              dsimp only [ρ']
              rw [setList_of_not_mem ρ satPairs (hsatFst ▸ hi)]
        · -- Subcase B: full block (`u.length < d' + 1`) + recursive encoding of `ρ₁`.
          have hlt : u.length < d' + 1 := Nat.lt_of_not_ge hle
          have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
          have hdepth_go : d' + 1 ≤ (canonicalDTGo F u ρ).depth := by
            rwa [← canonicalDT_eq_go_unsetLits F ρ hfind hu_ne]
          rcases exists_branchBits_of_depth_ge F u ρ (d' + 1) hu_nd hu_none hdepth_go with
            ⟨bs, hbsLen, hdepth1⟩
          let branchPairs := (u.map Literal.var).zip bs
          have hbrFst : branchPairs.map Prod.fst = u.map Literal.var :=
            List.map_fst_zip (by simp [hbsLen])
          have hbrLen : branchPairs.length = u.length := by
            simp [branchPairs, hbsLen]
          have hbrNone : ∀ p ∈ branchPairs, ρ p.1 = none := by
            intro p hp
            have hmem : p.1 ∈ u.map Literal.var := hbrFst ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
            rcases List.mem_map.mp hmem with ⟨ℓ, hℓ, hvar⟩
            rw [← hvar]
            exact hu_none ℓ hℓ
          let ρ₁ := setList ρ branchPairs
          have hρ₁_stars : ρ₁.starCount = ρ.starCount - u.length := by
            rw [← hbrLen]
            exact starCount_setList_of_none ρ branchPairs (hbrFst ▸ hu_nd) hbrNone
          have hd_sub_lt : d' + 1 - u.length < d' + 1 := by omega
          rcases ih (d' + 1 - u.length) hd_sub_lt ρ₁ hdepth1 with
            ⟨ρ₁', restAdv, hrestLen, hρ₁'_ext, hρ₁'_stars, hrestDec⟩
          let satPairs : List (Fin n × Bool) := u.map (fun ℓ => (ℓ.var, ℓ.pos))
          have hsatFst : satPairs.map Prod.fst = u.map Literal.var := by
            simp [satPairs, List.map_map, Function.comp_def]
          let ρ' := setList ρ₁' satPairs
          have hρ'_ext : ρ'.Extends ρ := by
            intro i c hi
            have hnotu : i ∉ u.map Literal.var := by
              intro hmem
              rcases List.mem_map.mp hmem with ⟨ℓ, hℓ, hvar⟩
              rw [← hvar, hu_none ℓ hℓ] at hi
              cases hi
            dsimp only [ρ']
            rw [setList_of_not_mem ρ₁' satPairs (hsatFst ▸ hnotu)]
            have hρ₁i : ρ₁ i = some c := by
              dsimp only [ρ₁]
              rw [setList_of_not_mem ρ branchPairs (hbrFst ▸ hnotu), hi]
            exact hρ₁'_ext i c hρ₁i
          have hρ₁'_some_on_sat : ∀ p ∈ satPairs, ∃ c, ρ₁' p.1 = some c := by
            intro p hp
            rcases List.mem_map.mp hp with ⟨ℓ, hℓ, rfl⟩
            have hmem : ℓ.var ∈ branchPairs.map Prod.fst :=
              hbrFst ▸ List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩
            rcases List.mem_map.mp hmem with ⟨⟨v, b⟩, hvb, hv⟩
            dsimp only at hv
            have hρ₁v : ρ₁ v = some b :=
              setList_mem_of_nodup ρ branchPairs (hbrFst ▸ hu_nd) hvb
            exact ⟨b, by rw [← hv]; exact hρ₁'_ext v b hρ₁v⟩
          have hρ'_stars : ρ'.starCount = ρ.starCount - (d' + 1) := by
            have hst : ρ'.stars = ρ₁'.stars := stars_setList_of_isSome ρ₁' satPairs hρ₁'_some_on_sat
            have hsc : ρ'.starCount = ρ₁'.starCount := congrArg Finset.card hst
            rw [hsc, hρ₁'_stars, hρ₁_stars]
            omega
          have hTnotf' : T.isFalsified ρ' = false := by
            simp only [Term.isFalsified, List.any_eq_false]
            intro ℓ hℓ
            cases hρℓ : ρ ℓ.var with
            | some c =>
              have hfl : ℓ.isFalsified ρ = false := by
                by_contra h
                have ht : ℓ.isFalsified ρ = true := by cases h' : ℓ.isFalsified ρ <;> simp_all
                have : T.isFalsified ρ = true := List.any_eq_true.mpr ⟨ℓ, hℓ, ht⟩
                simp [hTnotf] at this
              have hc : c = ℓ.pos := by
                cases c <;> cases hp : ℓ.pos <;> simp [Literal.isFalsified, hρℓ, hp] at hfl ⊢
              have hρ'ℓ : ρ' ℓ.var = some ℓ.pos := hρ'_ext ℓ.var ℓ.pos (hc ▸ hρℓ)
              simp [Literal.isFalsified, hρ'ℓ]
            | none =>
              have hℓu : ℓ ∈ u := List.mem_filter.mpr ⟨hℓ, by simp [Literal.isUnset, hρℓ]⟩
              have hρ'ℓ : ρ' ℓ.var = some ℓ.pos :=
                setList_mem_of_nodup ρ₁' satPairs (hsatFst ▸ hu_nd)
                  (List.mem_map.mpr ⟨ℓ, hℓu, rfl⟩)
              simp [Literal.isFalsified, hρ'ℓ]
          have hfind' : F.firstNonFalsified ρ' = some T :=
            DNF.firstNonFalsified_eq_of_extends hfind hρ'_ext hTnotf'
          rcases exists_blockSteps F T hTw u bs hu_ne hbsLen hu_subT with
            ⟨steps, hstepsLen, hstepsNe, hstepsDec⟩
          refine ⟨ρ', steps ++ restAdv, by simp [hstepsLen, hrestLen]; omega, hρ'_ext,
            hρ'_stars, ?_⟩
          cases hsteps : steps with
          | nil => exact absurd hsteps hstepsNe
          | cons s ss =>
            have hdec1 :
                decodeAux F none ρ' ((s :: ss) ++ restAdv) =
                  decodeAux F (some T) ρ' ((s :: ss) ++ restAdv) := by
              simp [decodeAux, hfind']
            rw [hdec1, ← hsteps, hstepsDec ρ' restAdv]
            have hset_back : setList ρ' branchPairs = ρ₁' := by
              funext i
              by_cases hi : i ∈ u.map Literal.var
              · have hmem : i ∈ branchPairs.map Prod.fst := hbrFst ▸ hi
                rcases List.mem_map.mp hmem with ⟨⟨v, b⟩, hvb, hv⟩
                dsimp only at hv
                subst hv
                rw [setList_mem_of_nodup ρ' branchPairs (hbrFst ▸ hu_nd) hvb]
                have hρ₁v : ρ₁ v = some b :=
                  setList_mem_of_nodup ρ branchPairs (hbrFst ▸ hu_nd) hvb
                exact (hρ₁'_ext v b hρ₁v).symm
              · rw [setList_of_not_mem ρ' branchPairs (hbrFst ▸ hi)]
                dsimp only [ρ']
                rw [setList_of_not_mem ρ₁' satPairs (hsatFst ▸ hi)]
            rw [hset_back, hrestDec]
            simpa [ρ₁, hbrFst] using unsetList_setList_eq_of_none ρ branchPairs hbrNone

/-- **Razborov's Combinatorial Switching Lemma**: for any clean `w`-DNF `F` and `d ≤ s`,
the number of bad restrictions with `s` stars is at most
`|(restrictionsWithStars n (s - d))| * (4 * w) ^ d`. -/
theorem switching_lemma_card {n w : ℕ} {F : DNF n} (hF : F.IsWidth w) (s d : ℕ) :
    (badRestrictions F s d).card ≤ (restrictionsWithStars n (s - d)).card * (4 * w) ^ d := by
  classical
  by_cases hds : d ≤ s
  · -- For each `ρ ∈ badRestrictions F s d`, pick its Razborov encoding `(ρ', adv)`.
    have henc :
        ∀ ρ, ρ ∈ badRestrictions F s d →
          ∃ p : Restriction n × (Fin d → AdviceStep w),
            p ∈ restrictionsWithStars n (s - d) ×ˢ (Finset.univ : Finset (Fin d → AdviceStep w)) ∧
            decodeAux F none p.1 (List.ofFn p.2) = ρ := by
      intro ρ hρ
      simp only [badRestrictions, restrictionsWithStars, Finset.mem_filter, Finset.mem_univ,
        true_and] at hρ
      rcases exists_razborov_encoding hF d ρ hρ.2 with ⟨ρ', adv, hlen, _, hstars, hdec⟩
      let f : Fin d → AdviceStep w := fun i => adv[i.val]'(by omega)
      have hofFn : List.ofFn f = adv := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i h1 h2
          simp [f]
      refine ⟨(ρ', f), ?_, by rwa [hofFn]⟩
      simp only [Finset.mem_product, restrictionsWithStars, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true]
      rw [hstars, hρ.1]
    let f : {ρ : Restriction n // ρ ∈ badRestrictions F s d} →
        {p : Restriction n × (Fin d → AdviceStep w) //
          p ∈ restrictionsWithStars n (s - d) ×ˢ (Finset.univ : Finset (Fin d → AdviceStep w))} :=
      fun ⟨ρ, hρ⟩ => ⟨(henc ρ hρ).choose, (henc ρ hρ).choose_spec.1⟩
    have hfinj : Function.Injective f := by
      intro ⟨ρ₁, hρ₁⟩ ⟨ρ₂, hρ₂⟩ hfeq
      have hval : (henc ρ₁ hρ₁).choose = (henc ρ₂ hρ₂).choose := congrArg Subtype.val hfeq
      have h1 := (henc ρ₁ hρ₁).choose_spec.2
      have h2 := (henc ρ₂ hρ₂).choose_spec.2
      apply Subtype.ext
      dsimp only
      rw [← h1, ← h2, hval]
    have hcard_le := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_coe, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, card_adviceStep] at hcard_le
    exact hcard_le
  · rw [badRestrictions_eq_empty_of_lt F (Nat.lt_of_not_ge hds)]
    simp

/-- Exact 1-step binomial inequality: for `1 ≤ t ≤ s ≤ n`,
`n.choose (t - 1) * (n - s + 1) ≤ n.choose t * s`. -/
private lemma choose_pred_mul_le {n s t : ℕ} (ht1 : 1 ≤ t) (hts : t ≤ s) (hsn : s ≤ n) :
    n.choose (t - 1) * (n - s + 1) ≤ n.choose t * s := by
  have hid : n.choose t * t = n.choose (t - 1) * (n - t + 1) := by
    cases t with
    | zero => omega
    | succ k =>
      have h1 := Nat.choose_succ_right_eq n k
      -- `n.choose (k + 1) * (k + 1) = n.choose k * (n - k)`
      have hnk : n - (k + 1) + 1 = n - k := by omega
      rw [Nat.add_sub_cancel, hnk]
      exact h1
  have hle1 : n.choose (t - 1) * (n - s + 1) ≤ n.choose (t - 1) * (n - t + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hle2 : n.choose t * t ≤ n.choose t * s :=
    Nat.mul_le_mul_left _ hts
  omega

/-- Iterated binomial inequality: for `d ≤ s ≤ n`,
`n.choose (s - d) * (n - s + 1) ^ d ≤ n.choose s * s ^ d`. -/
private lemma choose_sub_mul_pow_le {n s d : ℕ} (hds : d ≤ s) (hsn : s ≤ n) :
    n.choose (s - d) * (n - s + 1) ^ d ≤ n.choose s * s ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hks : k ≤ s := by omega
    have h1 : 1 ≤ s - k := by omega
    have h2 : s - k ≤ s := Nat.sub_le s k
    have hstep := choose_pred_mul_le h1 h2 hsn
    have hsub : s - (k + 1) = (s - k) - 1 := by omega
    calc
      n.choose (s - (k + 1)) * (n - s + 1) ^ (k + 1)
          = (n.choose ((s - k) - 1) * (n - s + 1)) * (n - s + 1) ^ k := by
            rw [hsub, pow_succ]; ring
      _ ≤ (n.choose (s - k) * s) * (n - s + 1) ^ k :=
            Nat.mul_le_mul_right _ hstep
      _ = (n.choose (s - k) * (n - s + 1) ^ k) * s := by ring
      _ ≤ (n.choose s * s ^ k) * s :=
            Nat.mul_le_mul_right _ (ih hks)
      _ = n.choose s * s ^ (k + 1) := by rw [pow_succ]; ring

/-- **Håstad's Switching Lemma (exact `ℕ` form)**: for any clean `w`-DNF `F` on `n` variables,
`s ≤ n`, and any depth threshold `d`,
`|(badRestrictions F s d)| * (n - s + 1) ^ d ≤ |(restrictionsWithStars n s)| * (8 * w * s) ^ d`. -/
theorem switching_lemma_nat {n w : ℕ} {F : DNF n} (hF : F.IsWidth w) {s : ℕ} (hsn : s ≤ n)
    (d : ℕ) :
    (badRestrictions F s d).card * (n - s + 1) ^ d ≤
      (restrictionsWithStars n s).card * (8 * w * s) ^ d := by
  by_cases hds : d ≤ s
  · have hcard := switching_lemma_card hF s d
    have h1 : (badRestrictions F s d).card * (n - s + 1) ^ d ≤
        ((restrictionsWithStars n (s - d)).card * (4 * w) ^ d) * (n - s + 1) ^ d :=
      Nat.mul_le_mul_right _ hcard
    rw [card_restrictionsWithStars] at h1
    rw [card_restrictionsWithStars]
    have hexp : n - (s - d) = (n - s) + d := by omega
    rw [hexp, pow_add] at h1
    have hch := choose_sub_mul_pow_le hds hsn
    calc
      (badRestrictions F s d).card * (n - s + 1) ^ d
          ≤ (n.choose (s - d) * (2 ^ (n - s) * 2 ^ d) * (4 * w) ^ d) * (n - s + 1) ^ d := h1
      _ = (n.choose (s - d) * (n - s + 1) ^ d) * (2 ^ (n - s) * (2 ^ d * (4 * w) ^ d)) := by ring
      _ ≤ (n.choose s * s ^ d) * (2 ^ (n - s) * (2 ^ d * (4 * w) ^ d)) :=
            Nat.mul_le_mul_right _ hch
      _ = n.choose s * 2 ^ (n - s) * (2 ^ d * (4 * w) ^ d * s ^ d) := by ring
      _ = n.choose s * 2 ^ (n - s) * (2 * (4 * w) * s) ^ d := by
            rw [← mul_pow, ← mul_pow]
      _ = n.choose s * 2 ^ (n - s) * (8 * w * s) ^ d := by
            have h8 : 2 * (4 * w) * s = 8 * w * s := by ring
            rw [h8]
  · rw [badRestrictions_eq_empty_of_lt F (Nat.lt_of_not_ge hds)]
    simp

/-- Ratio of restrictions with `s - d` stars to restrictions with `s` stars:
`|(restrictionsWithStars n (s - d))| / |(restrictionsWithStars n s)| ≤ (2 s / (n - s + 1)) ^ d`. -/
theorem switching_lemma_ratio {n s d : ℕ} (hds : d ≤ s) (hsn : s ≤ n) :
    ((restrictionsWithStars n (s - d)).card : ℚ) / (restrictionsWithStars n s).card ≤
      ((2 * s : ℚ) / (n - s + 1 : ℕ)) ^ d := by
  have hRpos : (0 : ℚ) < (restrictionsWithStars n s).card := by
    rw [card_restrictionsWithStars]
    have hch : 0 < n.choose s := Nat.choose_pos hsn
    have hpow : 0 < 2 ^ (n - s) := by positivity
    exact_mod_cast Nat.mul_pos hch hpow
  have hDpos : (0 : ℚ) < ((n - s + 1 : ℕ) : ℚ) := by
    have : 0 < n - s + 1 := Nat.succ_pos _
    exact_mod_cast this
  have hDpow : (0 : ℚ) < ((n - s + 1 : ℕ) : ℚ) ^ d := pow_pos hDpos d
  rw [div_pow, div_le_div_iff₀ hRpos hDpow]
  have hnat :
      (restrictionsWithStars n (s - d)).card * (n - s + 1) ^ d ≤
        (restrictionsWithStars n s).card * (2 * s) ^ d := by
    rw [card_restrictionsWithStars, card_restrictionsWithStars]
    have hexp : n - (s - d) = (n - s) + d := by omega
    rw [hexp, pow_add]
    have hch := choose_sub_mul_pow_le hds hsn
    calc
      n.choose (s - d) * (2 ^ (n - s) * 2 ^ d) * (n - s + 1) ^ d
          = (n.choose (s - d) * (n - s + 1) ^ d) * (2 ^ (n - s) * 2 ^ d) := by ring
      _ ≤ (n.choose s * s ^ d) * (2 ^ (n - s) * 2 ^ d) := Nat.mul_le_mul_right _ hch
      _ = n.choose s * 2 ^ (n - s) * (2 * s) ^ d := by rw [mul_pow]; ring
  have hcast :
      (((restrictionsWithStars n (s - d)).card * (n - s + 1) ^ d : ℕ) : ℚ) ≤
        (((restrictionsWithStars n s).card * (2 * s) ^ d : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hcast ⊢
  linarith

/-- **Håstad's Switching Lemma (exact `ℚ` probability bound)**:
`Pr_{ρ ∼ R_s}[depth(canonicalDT F ρ) ≥ d] ≤ (8 w s / (n - s + 1)) ^ d`. -/
theorem switching_lemma_prob {n w : ℕ} {F : DNF n} (hF : F.IsWidth w) {s : ℕ} (hsn : s ≤ n)
    (d : ℕ) :
    ((badRestrictions F s d).card : ℚ) / (restrictionsWithStars n s).card ≤
      ((8 * w * s : ℚ) / (n - s + 1 : ℕ)) ^ d := by
  have hRpos : (0 : ℚ) < (restrictionsWithStars n s).card := by
    rw [card_restrictionsWithStars]
    have hch : 0 < n.choose s := Nat.choose_pos hsn
    have hpow : 0 < 2 ^ (n - s) := by positivity
    exact_mod_cast Nat.mul_pos hch hpow
  have hDpos : (0 : ℚ) < ((n - s + 1 : ℕ) : ℚ) := by
    have : 0 < n - s + 1 := Nat.succ_pos _
    exact_mod_cast this
  have hDpow : (0 : ℚ) < ((n - s + 1 : ℕ) : ℚ) ^ d := pow_pos hDpos d
  rw [div_pow, div_le_div_iff₀ hRpos hDpow]
  have hnat := switching_lemma_nat hF hsn d
  have hcast :
      (((badRestrictions F s d).card * (n - s + 1) ^ d : ℕ) : ℚ) ≤
        (((restrictionsWithStars n s).card * (8 * w * s) ^ d : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hcast ⊢
  linarith

/-- **Håstad's Switching Lemma (standard form for `2 * s ≤ n`)**:
`Pr_{ρ ∼ R_s}[depth(canonicalDT F ρ) ≥ d] ≤ (16 w s / n) ^ d`. -/
theorem switching_lemma_prob_half {n w : ℕ} {F : DNF n} (hF : F.IsWidth w) {s : ℕ}
    (h2s : 2 * s ≤ n) (hn : 0 < n) (d : ℕ) :
    ((badRestrictions F s d).card : ℚ) / (restrictionsWithStars n s).card ≤
      ((16 * w * s : ℚ) / n) ^ d := by
  have hsn : s ≤ n := by omega
  refine le_trans (switching_lemma_prob hF hsn d) ?_
  have hDpos : (0 : ℚ) < ((n - s + 1 : ℕ) : ℚ) := by
    have : 0 < n - s + 1 := Nat.succ_pos _
    exact_mod_cast this
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hbase_nn : (0 : ℚ) ≤ (8 * w * s : ℚ) / ((n - s + 1 : ℕ) : ℚ) := by positivity
  refine pow_le_pow_left₀ hbase_nn ?_ d
  rw [div_le_div_iff₀ hDpos hn_pos]
  have hns : (n : ℚ) ≤ 2 * ((n - s + 1 : ℕ) : ℚ) := by
    have hnat : n ≤ 2 * (n - s + 1) := by omega
    exact_mod_cast hnat
  have hws_nn : (0 : ℚ) ≤ (8 * w * s : ℚ) := by positivity
  nlinarith

/-! ## Section 4: Exact Depth-2 Parity Lower Bounds -/

/-- The `n`-bit Boolean parity function: `true` iff the number of `true` coordinates is odd. -/
def parity (n : ℕ) (x : Fin n → Bool) : Bool :=
  (Finset.univ.filter (fun i => x i = true)).card % 2 == 1

/-- Flipping any single coordinate `i` flips the output of `parity n`. -/
theorem parity_flip_coord {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    parity n (Function.update x i (!x i)) = !parity n x := by
  simp only [parity]
  set S := Finset.univ.filter (fun j : Fin n => x j = true)
  set S' := Finset.univ.filter (fun j : Fin n => Function.update x i (!x i) j = true)
  by_cases hxi : x i = true
  · have hiS : i ∈ S := by simp [S, hxi]
    have hS' : S' = S.erase i := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [S', hxi]
      · simp [S', S, hj]
    have hcard : S'.card = S.card - 1 := by
      rw [hS', Finset.card_erase_of_mem hiS]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
    rw [hcard]
    have hmod : S.card % 2 = 0 ∨ S.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S.card
    rcases hmod with h | h
    · have h1 : (S.card - 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (S.card - 1) % 2 = 0 := by omega
      simp [h, h1]
  · have hxif : x i = false := by cases h : x i <;> simp_all
    have hiS : i ∉ S := by simp [S, hxif]
    have hS' : S' = insert i S := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [S', hxif]
      · simp [S', S, hj]
    have hcard : S'.card = S.card + 1 := by
      rw [hS', Finset.card_insert_of_notMem hiS]
    rw [hcard]
    have hmod : S.card % 2 = 0 ∨ S.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S.card
    rcases hmod with h | h
    · have h1 : (S.card + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (S.card + 1) % 2 = 0 := by omega
      simp [h, h1]

private lemma decisionTree_depth_ge_starCount_of_parity {n : ℕ} :
    ∀ (T : DecisionTree n) (ρ : Restriction n),
      (∀ x, T.eval (ρ.extend x) = parity n (ρ.extend x)) →
      ρ.starCount ≤ T.depth
  | .leaf b, ρ, hcomp => by
    by_contra hlt
    have hpos : 0 < ρ.starCount := by
      simp only [DecisionTree.depth] at hlt
      omega
    rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
    have hnone : ρ i = none := Restriction.mem_stars_iff.mp hi
    let x₀ : Fin n → Bool := fun _ => false
    let x₁ : Fin n → Bool := Function.update x₀ i true
    have hflip : ρ.extend x₁ = Function.update (ρ.extend x₀) i (!(ρ.extend x₀ i)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [Restriction.extend, hnone, x₀, x₁]
      · simp [Restriction.extend, x₁, hj]
    have h0 : b = parity n (ρ.extend x₀) := hcomp x₀
    have h1 : b = parity n (ρ.extend x₁) := hcomp x₁
    rw [hflip, parity_flip_coord, ← h0] at h1
    cases b <;> simp at h1
  | .branch v t0 t1, ρ, hcomp => by
    cases hρv : ρ v with
    | none =>
      have h0 : ∀ x, t0.eval ((ρ.set v false).extend x) = parity n ((ρ.set v false).extend x) := by
        intro x
        let y := Function.update x v false
        have heq : (ρ.set v false).extend x = ρ.extend y := by
          funext j
          by_cases hj : j = v
          · subst hj; simp [Restriction.extend, Restriction.set, hρv, y]
          · simp [Restriction.extend, Restriction.set, y, hj]
        have hyv : (ρ.extend y) v = false := by simp [Restriction.extend, hρv, y]
        rw [heq]
        have hc := hcomp y
        simp only [DecisionTree.eval, hyv, Bool.false_eq_true, ↓reduceIte] at hc
        exact hc
      have ih0 := decisionTree_depth_ge_starCount_of_parity t0 (ρ.set v false) h0
      rw [Restriction.starCount_set_of_none hρv false] at ih0
      have hpos : 0 < ρ.starCount := Finset.card_pos.mpr ⟨v, Restriction.mem_stars_iff.mpr hρv⟩
      simp only [DecisionTree.depth]
      omega
    | some b =>
      cases b with
      | false =>
        have h0 : ∀ x, t0.eval (ρ.extend x) = parity n (ρ.extend x) := by
          intro x
          have hc := hcomp x
          have hxv : (ρ.extend x) v = false := by simp [Restriction.extend, hρv]
          simp only [DecisionTree.eval, hxv, Bool.false_eq_true, ↓reduceIte] at hc
          exact hc
        have ih0 := decisionTree_depth_ge_starCount_of_parity t0 ρ h0
        simp only [DecisionTree.depth]
        omega
      | true =>
        have h1 : ∀ x, t1.eval (ρ.extend x) = parity n (ρ.extend x) := by
          intro x
          have hc := hcomp x
          have hxv : (ρ.extend x) v = true := by simp [Restriction.extend, hρv]
          simp only [DecisionTree.eval, hxv, ↓reduceIte] at hc
          exact hc
        have ih1 := decisionTree_depth_ge_starCount_of_parity t1 ρ h1
        simp only [DecisionTree.depth]
        omega

/-- Every decision tree computing `parity n` has depth at least `n`. -/
theorem parity_decisionTree_depth_ge {n : ℕ} {T : DecisionTree n}
    (hT : T.Computes (parity n)) : n ≤ T.depth := by
  let ρ₀ : Restriction n := fun _ => none
  have hstar : ρ₀.starCount = n := by
    simp [Restriction.starCount, Restriction.stars, ρ₀]
  have hcomp : ∀ x, T.eval (ρ₀.extend x) = parity n (ρ₀.extend x) := by
    intro x
    have hext : ρ₀.extend x = x := by
      funext i
      simp [Restriction.extend, ρ₀]
    rw [hext]
    exact hT x
  simpa [hstar] using decisionTree_depth_ge_starCount_of_parity T ρ₀ hcomp

/-- Complete decision tree of depth `k` accumulating the parity of the first `k` coordinates. -/
private def parityTreeAux {n : ℕ} : (k : ℕ) → k ≤ n → Bool → DecisionTree n
  | 0, _, acc => .leaf acc
  | k + 1, hk, acc =>
    .branch ⟨k, hk⟩
      (parityTreeAux k (Nat.le_of_succ_le hk) acc)
      (parityTreeAux k (Nat.le_of_succ_le hk) (!acc))

private lemma parityTreeAux_depth {n : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : Bool), (parityTreeAux (n := n) k hk acc).depth = k
  | 0, _, _ => rfl
  | k + 1, hk, acc => by
    simp only [parityTreeAux, DecisionTree.depth, parityTreeAux_depth k]
    omega

private lemma parityTreeAux_eval {n : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : Bool) (x : Fin n → Bool),
      (parityTreeAux (n := n) k hk acc).eval x =
        xor acc ((Finset.univ.filter (fun i : Fin n => i.val < k ∧ x i = true)).card % 2 == 1)
  | 0, _, acc, x => by
    simp [parityTreeAux, DecisionTree.eval]
  | k + 1, hk, acc, x => by
    simp only [parityTreeAux, DecisionTree.eval]
    set S := Finset.univ.filter (fun i : Fin n => i.val < k ∧ x i = true)
    set S' := Finset.univ.filter (fun i : Fin n => i.val < k + 1 ∧ x i = true)
    cases hxk : x ⟨k, hk⟩ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [parityTreeAux_eval k (Nat.le_of_succ_le hk) acc x]
      have hEq : S' = S := by
        ext i
        simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hxi⟩
          refine ⟨?_, hxi⟩
          by_cases heq : i.val = k
          · have hi : i = ⟨k, hk⟩ := Fin.ext heq
            rw [hi, hxk] at hxi
            cases hxi
          · omega
        · rintro ⟨hlt, hxi⟩
          exact ⟨by omega, hxi⟩
      rw [hEq]
    | true =>
      simp only [↓reduceIte]
      rw [parityTreeAux_eval k (Nat.le_of_succ_le hk) (!acc) x]
      have hnot : (⟨k, hk⟩ : Fin n) ∉ S := by simp [S]
      have hEq : S' = insert ⟨k, hk⟩ S := by
        ext i
        simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hxi⟩
          by_cases heq : i.val = k
          · left; exact Fin.ext heq
          · right; exact ⟨by omega, hxi⟩
        · rintro (rfl | ⟨hlt, hxi⟩)
          · exact ⟨Nat.lt_succ_self k, hxk⟩
          · exact ⟨by omega, hxi⟩
      change xor (!acc) (S.card % 2 == 1) = xor acc (S'.card % 2 == 1)
      rw [hEq, Finset.card_insert_of_notMem hnot]
      have hmod : S.card % 2 = 0 ∨ S.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S.card
      rcases hmod with h | h
      · have h1 : (S.card + 1) % 2 = 1 := by omega
        cases acc <;> simp [h, h1]
      · have h1 : (S.card + 1) % 2 = 0 := by omega
        cases acc <;> simp [h, h1]

/-- Matching upper bound: there exists a decision tree of depth exactly `n` computing `parity n`. -/
theorem exists_decisionTree_parity (n : ℕ) :
    ∃ T : DecisionTree n, T.Computes (parity n) ∧ T.depth = n := by
  refine ⟨parityTreeAux n le_rfl false, ?_, parityTreeAux_depth n le_rfl false⟩
  intro x
  rw [parityTreeAux_eval n le_rfl false x]
  simp [parity]

/-- In any DNF computing `parity n`, every satisfiable term must mention every variable `i`. -/
theorem parity_dnf_term_mem_vars {n : ℕ} {F : DNF n} (hF : ∀ x, F.eval x = parity n x)
    {T : Term n} (hT : T ∈ F) (hsat : ∃ x, T.eval x = true) (i : Fin n) :
    i ∈ T.map Literal.var := by
  rcases hsat with ⟨x, hx⟩
  by_contra hnotmem
  let x' := Function.update x i (!x i)
  have hTeq : T.eval x' = T.eval x := by
    have haux : ∀ L : Term n, i ∉ L.map Literal.var → L.eval x' = L.eval x := by
      intro L hL
      induction L with
      | nil => rfl
      | cons ℓ rest ih =>
        simp only [List.map_cons, List.mem_cons, not_or] at hL
        have hℓ : ℓ.eval x' = ℓ.eval x := by
          simp [Literal.eval, x', Ne.symm hL.1]
        simp only [Term.eval, List.all_cons, hℓ]
        congr 1
        exact ih hL.2
    exact haux T hnotmem
  have hFx : F.eval x = true := List.any_eq_true.mpr ⟨T, hT, hx⟩
  have hFx' : F.eval x' = true := List.any_eq_true.mpr ⟨T, hT, by rw [hTeq, hx]⟩
  have hpx : parity n x = true := (hF x).symm.trans hFx
  have hpx' : parity n x' = true := (hF x').symm.trans hFx'
  rw [parity_flip_coord, hpx] at hpx'
  cases hpx'

/-- Every satisfiable term of a DNF computing `parity n` has width at least `n`. -/
theorem parity_dnf_term_width_ge {n : ℕ} {F : DNF n} (hF : ∀ x, F.eval x = parity n x)
    {T : Term n} (hT : T ∈ F) (hsat : ∃ x, T.eval x = true) :
    n ≤ T.length := by
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ (T.map Literal.var).toFinset := by
    intro i _
    exact List.mem_toFinset.mpr (parity_dnf_term_mem_vars hF hT hsat i)
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (T.map Literal.var).toFinset.card := Finset.card_le_card hsub
    _ ≤ (T.map Literal.var).length := List.toFinset_card_le _
    _ = T.length := List.length_map _

/-- In a clean DNF computing `parity n`, every satisfiable term has width equal to `n`. -/
theorem parity_dnf_term_width_eq {n : ℕ} {F : DNF n} (hF : ∀ x, F.eval x = parity n x)
    {T : Term n} (hT : T ∈ F) (hnd : T.NodupVars) (hsat : ∃ x, T.eval x = true) :
    T.length = n := by
  have hge := parity_dnf_term_width_ge hF hT hsat
  have hle : T.length ≤ n := by
    calc
      T.length = (T.map Literal.var).length := (List.length_map _).symm
      _ = (T.map Literal.var).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  omega

/-- Every satisfiable term of a DNF computing `parity n` accepts at most one input. -/
private lemma parity_dnf_term_unique_input {n : ℕ} {F : DNF n} (hF : ∀ x, F.eval x = parity n x)
    {T : Term n} (hT : T ∈ F) {x y : Fin n → Bool}
    (hx : T.eval x = true) (hy : T.eval y = true) : x = y := by
  funext i
  have hi : i ∈ T.map Literal.var := parity_dnf_term_mem_vars hF hT ⟨x, hx⟩ i
  rcases List.mem_map.mp hi with ⟨ℓ, hℓ, rfl⟩
  have hℓx : ℓ.eval x = true := (List.all_eq_true.mp hx) ℓ hℓ
  have hℓy : ℓ.eval y = true := (List.all_eq_true.mp hy) ℓ hℓ
  simp only [Literal.eval, beq_iff_eq] at hℓx hℓy
  exact hℓx.trans hℓy.symm

/-- For `n ≥ 1`, `parity n` accepts exactly `2 ^ (n - 1)` inputs. -/
theorem card_parity_true {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun x : Fin n → Bool => parity n x = true)).card = 2 ^ (n - 1) := by
  set P := Finset.univ.filter (fun x : Fin n → Bool => parity n x = true)
  set Q := Finset.univ.filter (fun x : Fin n → Bool => parity n x = false)
  let i0 : Fin n := ⟨0, by omega⟩
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x i0 (!x i0)
  have hflip_inv : ∀ x, flip (flip x) = x := by
    intro x
    funext j
    by_cases hj : j = i0
    · subst hj; simp [flip]
    · simp [flip, hj]
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun x _ => flip x) ?_ ?_ ?_
    · intro x hx
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [flip, parity_flip_coord, hx]
    · intro x _ y _ hxy
      have := congrArg flip hxy
      rwa [hflip_inv, hflip_inv] at this
    · intro y hy
      refine ⟨flip y, ?_, hflip_inv y⟩
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simp [flip, parity_flip_coord, hy]
  have hunion : P ∪ Q = Finset.univ := by
    ext x
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases parity n x <;> simp
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxQ
    rw [hxP] at hxQ
    cases hxQ
  have hsum : P.card + Q.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  omega

/-- **Exact Depth-2 Parity Lower Bound**: for `n ≥ 1`, any DNF computing `parity n` has at least
`2 ^ (n - 1)` terms. -/
theorem parity_dnf_size_ge {n : ℕ} (hn : 1 ≤ n) {F : DNF n}
    (hF : ∀ x, F.eval x = parity n x) : 2 ^ (n - 1) ≤ F.length := by
  classical
  set P := Finset.univ.filter (fun x : Fin n → Bool => parity n x = true)
  rw [← card_parity_true hn]
  have hex : ∀ x ∈ P, ∃ i : Fin F.length, (F[i.val]).eval x = true := by
    intro x hx
    have hpx : parity n x = true := (Finset.mem_filter.mp hx).2
    have hFx : F.eval x = true := (hF x).trans hpx
    rcases List.any_eq_true.mp hFx with ⟨T, hT, hxT⟩
    rcases List.getElem_of_mem hT with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, hxT⟩
  let φ : {x : Fin n → Bool // x ∈ P} → Fin F.length := fun ⟨x, hx⟩ => (hex x hx).choose
  have hφinj : Function.Injective φ := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxT := (hex x hx).choose_spec
    have hyT := (hex y hy).choose_spec
    have hidx : (hex x hx).choose = (hex y hy).choose := hxy
    rw [← hidx] at hyT
    exact Subtype.ext (parity_dnf_term_unique_input hF (List.getElem_mem _) hxT hyT)
  have hle := Fintype.card_le_of_injective φ hφinj
  simpa only [Fintype.card_coe, Fintype.card_fin] using hle

end ComplexityTheory
