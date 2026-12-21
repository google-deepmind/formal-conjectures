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
import Std

/-! Exact grid threshold for three phases adding to an integer. -/
namespace Thirds

def Near (p w a : Int) : Prop :=
  ∃ k : Int, -w ≤ a - p*k ∧ a - p*k ≤ w

def Covers (p w : Int) : Prop :=
  ∀ a b c : Int, p ∣ a + b + c → Near p w a ∨ Near p w b ∨ Near p w c

theorem interior {p w a : Int} (hp : 0 < p) :
    ¬ Near p w a ↔ w < a % p ∧ a % p < p - w := by
  have he := Int.emod_add_ediv a p
  have hr := Int.emod_nonneg a (show p ≠ 0 by omega)
  have hl := Int.emod_lt_of_pos a hp
  constructor
  · intro hn
    have h₀ : ¬ (-w ≤ a - p*(a/p) ∧ a - p*(a/p) ≤ w) :=
      fun h => hn ⟨_, h⟩
    have h₁ : ¬ (-w ≤ a - p*(a/p+1) ∧ a - p*(a/p+1) ≤ w) :=
      fun h => hn ⟨_, h⟩
    rw [Int.mul_add, Int.mul_one] at h₁
    omega
  · rintro ⟨_, _⟩ ⟨k, _, _⟩
    by_cases h : k ≤ a / p
    · have hmul := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ p by omega)
      omega
    · have hmul := Int.mul_le_mul_of_nonneg_left
        (show a / p + 1 ≤ k by omega) (show 0 ≤ p by omega)
      rw [Int.mul_add, Int.mul_one] at hmul
      omega

theorem residue_sum {p a b c : Int} (h : p ∣ a + b + c) :
    p ∣ a % p + b % p + c % p := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q - a/p - b/p - c/p, ?_⟩
  simp only [Int.mul_sub]
  have ha := Int.emod_add_ediv a p
  have hb := Int.emod_add_ediv b p
  have hc := Int.emod_add_ediv c p
  omega

theorem no_middle {p x : Int} (hp : 0 < p) (h : p ∣ x) :
    x ≤ p ∨ 2*p ≤ x := by
  obtain ⟨k, rfl⟩ := h
  by_cases hk : k ≤ 1
  · left
    simpa using Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ p by omega)
  · right
    have hmul := Int.mul_le_mul_of_nonneg_left
      (show 2 ≤ k by omega) (show 0 ≤ p by omega)
    omega

theorem upper {p w : Int} (hp : 0 < p) (hw : p / 3 ≤ w) : Covers p w := by
  intro a b c h
  by_cases ha : Near p w a
  · exact Or.inl ha
  by_cases hb : Near p w b
  · exact Or.inr (Or.inl hb)
  by_cases hc : Near p w c
  · exact Or.inr (Or.inr hc)
  have h₁ := (interior hp).mp ha
  have h₂ := (interior hp).mp hb
  have h₃ := (interior hp).mp hc
  have hsum := no_middle hp (residue_sum h)
  omega

theorem lower {p w : Int} (hp : 0 < p) (hw : w < p / 3) : ¬ Covers p w := by
  intro h
  have hx : ¬ Near p w (p / 3) := by
    apply (interior hp).mpr
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hy : ¬ Near p w (-(2*(p / 3))) := by
    rintro ⟨k,hk,hk'⟩
    by_cases hu : 0 ≤ k
    · have hmul := Int.mul_nonneg (show 0 ≤ p by omega) hu
      omega
    · have hmul := Int.mul_le_mul_of_nonneg_left
        (show k ≤ -1 by omega) (show 0 ≤ p by omega)
      rw [Int.mul_neg, Int.mul_one] at hmul
      omega
  have he := h (p/3) (p/3) (-(2*(p/3))) ⟨0, by rw [Int.mul_zero]; omega⟩
  exact he.elim hx (fun h' => h'.elim hx hy)

theorem grid_iff {p w : Int} (hp : 0 < p) : Covers p w ↔ p / 3 ≤ w := by
  constructor
  · intro h
    by_cases ht : p / 3 ≤ w
    · exact ht
    · exact False.elim (lower hp (by omega) h)
  · exact upper hp

#print axioms interior
#print axioms residue_sum
#print axioms no_middle
#print axioms upper
#print axioms lower
#print axioms grid_iff
end Thirds
