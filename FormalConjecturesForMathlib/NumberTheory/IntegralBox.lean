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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring

/-!
# Surface-area lower bounds for three-dimensional integral boxes

Helper lemmas certifying lower bounds on the half-surface area of all three-dimensional positive
integral boxes whose volume is a product of nine distinct primes.
-/

@[expose] public section

namespace IntegralBox

/-- Recursively checks that every partition of `qs` into three buckets of size at most `3`
(starting from partial products `v` and bucket counts `c`) satisfies
`S ≤ v 0 * v 1 + v 1 * v 2 + v 2 * v 0`. -/
def checkThreeWayBound (S : ℕ) : List ℕ → (Fin 3 → ℕ) → (Fin 3 → ℕ) → Bool
  | [], v, _ => decide (S ≤ v 0 * v 1 + v 1 * v 2 + v 2 * v 0)
  | q :: qs, v, c =>
    (List.finRange 3).all fun j ↦
      if c j < 3 then
        checkThreeWayBound S qs
          (Function.update v j (v j * q)) (Function.update c j (c j + 1))
      else true

/-- Soundness of `checkThreeWayBound` for any bucket assignment `f : Fin 9 → Fin 3`. -/
theorem checkThreeWayBound_sound {S : ℕ} (p : Fin 9 → ℕ) (f : Fin 9 → Fin 3) :
    ∀ (l : List (Fin 9)) (v c : Fin 3 → ℕ),
      (∀ j, c j + l.countP (f · == j) ≤ 3) →
      checkThreeWayBound S (l.map p) v c = true →
      let P j := v j * ((l.filter (f · == j)).map p).prod
      S ≤ P 0 * P 1 + P 1 * P 2 + P 2 * P 0
  | [], _, _, _, h => by simpa [checkThreeWayBound] using h
  | a :: l, v, c, hc, h => by
      have hfa : c (f a) < 3 := by have := hc (f a); simp at this; omega
      have hstep := List.all_eq_true.mp h (f a) (List.mem_finRange _)
      simp only [hfa, ↓reduceIte] at hstep
      have ih := checkThreeWayBound_sound p f l
        (Function.update v (f a) (v (f a) * p a)) (Function.update c (f a) (c (f a) + 1))
        (fun j ↦ by
          have := hc j
          simp only [List.countP_cons] at this
          by_cases hje : j = f a <;> simp [Function.update, hje] at this ⊢ <;> omega)
        hstep
      have hupd : ∀ j, Function.update v (f a) (v (f a) * p a) j *
          ((l.filter (f · == j)).map p).prod =
          v j * (((a :: l).filter (f · == j)).map p).prod := fun j ↦ by
        by_cases hje : j = f a
        · subst hje; simp [mul_assoc]
        · simp [Function.update, hje, Ne.symm hje]
      simpa [hupd] using ih

/-- If `p : Fin 9 → ℕ` consists of nine pairwise-coprime primes bounded above by `M`,
`M ^ 2 * S ≤ ∏ i, p i`, and `checkThreeWayBound` succeeds on `p`, then every three-factor
positive decomposition of `∏ i, p i` has half-surface area at least `S`. -/
theorem halfSurface_ge_of_nine_primes {p : Fin 9 → ℕ} {M S : ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hcop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hM : ∀ i, p i ≤ M) (hMS : M ^ 2 * S ≤ ∏ i, p i)
    (hchk : checkThreeWayBound S ((List.finRange 9).map p) (fun _ ↦ 1) (fun _ ↦ 0) = true)
    (e : Fin 3 → ℕ) (he_pos : ∀ j, 0 < e j) (he_prod : ∏ j, e j = ∏ i, p i) :
    S ≤ ∑ i : Fin 3, ∏ j ∈ Finset.univ.erase i, e j := by
  have hprod3 : e 0 * e 1 * e 2 = ∏ i, p i := by simpa [Fin.prod_univ_three, mul_assoc] using he_prod
  have hhs : ∑ i : Fin 3, ∏ j ∈ Finset.univ.erase i, e j =
      e 0 * e 1 + e 1 * e 2 + e 2 * e 0 := by
    simp [Fin.sum_univ_three, show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
      show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
      show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide]
    ring
  let f : Fin 9 → Fin 3 := fun i ↦ if p i ∣ e 0 then 0 else if p i ∣ e 1 then 1 else 2
  have hfdvd : ∀ i, p i ∣ e (f i) := fun i ↦ by
    have hd : p i ∣ e 0 * e 1 * e 2 := hprod3.symm ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    by_cases h0 : p i ∣ e 0; · simp [f, h0]
    by_cases h1 : p i ∣ e 1; · simp [f, h0, h1]
    simpa [f, h0, h1] using ((hp i).dvd_mul.mp hd).resolve_left (mt (hp i).dvd_mul.mp (not_or.mpr ⟨h0, h1⟩))
  let Q (j : Fin 3) : ℕ := ∏ i ∈ Finset.univ.filter (f · = j), p i
  have hQdvd : ∀ j, Q j ∣ e j := fun j ↦ by
    suffices ∀ s : Finset (Fin 9), (∀ i ∈ s, p i ∣ e j) → ∏ i ∈ s, p i ∣ e j from
      this _ fun i hi ↦ by simpa [(Finset.mem_filter.mp hi).2] using hfdvd i
    intro s hs; induction s using Finset.induction_on with
    | empty => exact one_dvd _
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (Nat.Coprime.prod_right fun i hi ↦ hcop a i (ne_of_mem_of_not_mem hi ha).symm)
        (hs a (Finset.mem_insert_self _ _)) (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  have hQprod : Q 0 * Q 1 * Q 2 = ∏ i, p i := by
    simpa [Q, Fin.prod_univ_three, mul_assoc] using
      Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := f) (f := p) (fun _ _ ↦ Finset.mem_univ _)
  have hNpos : 0 < ∏ i, p i := hprod3 ▸ mul_pos (mul_pos (he_pos 0) (he_pos 1)) (he_pos 2)
  have hQeq : ∀ j, e j = Q j := by
    rcases hQdvd 0 with ⟨k₀, hk₀⟩; rcases hQdvd 1 with ⟨k₁, hk₁⟩; rcases hQdvd 2 with ⟨k₂, hk₂⟩
    have hk : k₀ * k₁ * k₂ = 1 := Nat.eq_of_mul_eq_mul_left hNpos <| by
      calc (∏ i, p i) * (k₀ * k₁ * k₂) = (Q 0 * k₀) * (Q 1 * k₁) * (Q 2 * k₂) := by rw [← hQprod]; ring
        _ = (∏ i, p i) * 1 := by rw [← hk₀, ← hk₁, ← hk₂, hprod3, mul_one]
    have ⟨hk01, hk2⟩ := mul_eq_one.mp hk; have ⟨hk0, hk1⟩ := mul_eq_one.mp hk01
    intro j; match j with | 0 => simp [hk₀, hk0] | 1 => simp [hk₁, hk1] | 2 => simp [hk₂, hk2]
  by_cases hsmall : ∃ j : Fin 3, (Finset.univ.filter (f · = j)).card ≤ 2
  · rcases hsmall with ⟨j, hj⟩
    have hMpos : 0 < M := lt_of_lt_of_le (hp 0).pos (hM 0)
    have hle : e j ≤ M ^ 2 := by
      rw [hQeq j]
      calc Q j ≤ ∏ _ ∈ Finset.univ.filter (f · = j), M := Finset.prod_le_prod' fun i _ ↦ hM i
        _ ≤ M ^ 2 := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right hMpos hj
    have hmul : ∏ i, p i ≤ e j * ∑ i : Fin 3, ∏ k ∈ Finset.univ.erase i, e k :=
      he_prod.symm.trans_le <| (Finset.mul_prod_erase Finset.univ e (Finset.mem_univ j)).symm.trans_le <|
        Nat.mul_le_mul_left _ (Finset.single_le_sum (f := fun i ↦ ∏ k ∈ Finset.univ.erase i, e k)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    exact Nat.le_of_mul_le_mul_left (le_trans (le_trans (Nat.mul_le_mul_right S hle) hMS) hmul) (he_pos j)
  · have hge : ∀ j : Fin 3, 3 ≤ (Finset.univ.filter (f · = j)).card := fun j ↦ by
      have := not_exists.mp hsmall j; omega
    have hcsum : ∑ j : Fin 3, (Finset.univ.filter (f · = j)).card = 9 := by
      simpa using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := f) (fun _ _ ↦ Finset.mem_univ _)).symm
    have hcard : ∀ j : Fin 3, (Finset.univ.filter (f · = j)).card = 3 := by
      rw [Fin.sum_univ_three] at hcsum; have := hge 0; have := hge 1; have := hge 2
      intro j; match j with | 0 => omega | 1 => omega | 2 => omega
    have hflt : ∀ j : Fin 3, Finset.univ.filter (f · = j) = ((List.finRange 9).filter (f · == j)).toFinset :=
      fun j ↦ by ext i; simp
    have hcnt : ∀ j : Fin 3, (List.finRange 9).countP (f · == j) = 3 := fun j ↦ by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 9).filter _),
        ← hflt j, hcard j]
    have hP : ∀ j : Fin 3, (((List.finRange 9).filter (f · == j)).map p).prod = e j := fun j ↦ by
      rw [hQeq j]; dsimp only [Q]; rw [hflt j, List.prod_toFinset _ ((List.nodup_finRange 9).filter _)]
    simpa [hhs, hP 0, hP 1, hP 2] using
      checkThreeWayBound_sound p f (List.finRange 9) (fun _ ↦ 1) (fun _ ↦ 0)
        (fun j ↦ by simp [hcnt j]) hchk

end IntegralBox
