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
import RuzsaTransfer

namespace GreenTransfer

/- Any unbounded family of discrete upper exponents suffices, even if there
are gaps. The extraction of an integer exponent from a real one, and the
construction of the family, are described separately in 010.md. -/
open RuzsaTransfer

variable {W : Nat → Type} (size count : ∀ n, W n → Nat)
    (uniform : ∀ n, W n → Nat → Prop)

theorem weaker {b m : Nat} (h : Lower size count uniform b) (hm : b ≤ m) :
    Lower size count uniform m := by
  obtain ⟨k, hk, hq⟩ := h
  refine ⟨k, hk, ?_⟩
  intro q hpos
  obtain ⟨r, hr, t, ht⟩ := hq q hpos
  refine ⟨r, hr, t, ?_⟩
  intro n hn A hd hu
  exact Nat.le_trans (ht n hn A hd hu)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos hm)))

theorem noExponent
    (high : ∀ b : Nat, ∃ m ≥ b, Upper size count uniform m) :
    ¬ ∃ b : Nat, Lower size count uniform b := by
  rintro ⟨b,h⟩
  obtain ⟨m, hm, hU⟩ := high b
  exact incompatible size count uniform hU (weaker size count uniform h hm)

/-- Integer pair condition at H = 3, following Davis's project.
Only the implication to the finite palette statement is verified here. -/
def UniquePair (N : Nat) (χ : Int → Nat) : Prop :=
  ∀ u d : Int, d ≠ 0 → ∀ i j i' j' : Nat, i < j → j ≤ 3 → i' < j' → j' ≤ 3 →
    (1 ≤ u + i*d ∧ u + i*d ≤ N) → (1 ≤ u + j*d ∧ u + j*d ≤ N) →
    (1 ≤ u + i'*d ∧ u + i'*d ≤ N) → (1 ≤ u + j'*d ∧ u + j'*d ≤ N) →
    χ (u + i*d) = χ (u + j*d) → χ (u + i'*d) = χ (u + j'*d) →
    i = i' ∧ j = j'

theorem finitePalette {N K : Nat} (hN : 1 ≤ N) (χ : Int → Nat)
    (hχ : ∀ x : Int, 1 ≤ x → x ≤ N → χ x < K) (hp : UniquePair N χ) :
    ∃ c : Nat → Fin K, ∀ n d : Nat, 1 ≤ n → 1 ≤ d → n + 3*d ≤ N →
      ¬ (c n = c (n+3*d) ∧ c (n+d) = c (n+2*d)) := by
  have hk : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) (hχ 1 (by decide) (by omega))
  let c : Nat → Fin K := fun x =>
    if h : χ x < K then ⟨χ x, h⟩ else ⟨0,hk⟩
  have eq (x : Nat) (hx : 1 ≤ x) (hxn : x ≤ N) : (c x).val = χ x := by
    simp [c, hχ x (by omega) (by omega)]
  refine ⟨c, ?_⟩
  rintro n d hn hd ht ⟨a,b⟩
  have h₁ := congrArg Fin.val a
  have h₂ := congrArg Fin.val b
  rw [eq n hn (by omega), eq _ (by omega) ht] at h₁
  rw [eq (n+d) (by omega) (by omega), eq (n+2*d) (by omega) (by omega)] at h₂
  have h := hp n d (by omega) 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by simpa using h₁) (by simpa using h₂)
  exact Nat.zero_ne_one h.1

#print axioms noExponent
#print axioms finitePalette
end GreenTransfer
