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
import FormalConjectures.Wikipedia.Selfridge

/-! Seven pairwise coprime parts of Fermat number 12 and a conditional decrease. -/

namespace Batch107
open Selfridge
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def parts : Fin 7 → ℕ :=
  ![114689, 26017793, 63766529, 190274191361, 1256132134125569,
    568630647535356955169033410940867804839360742060818433,
    (2^4096 + 1) / (114689 * 26017793 * 63766529 * 190274191361 *
      1256132134125569 * 568630647535356955169033410940867804839360742060818433)]

theorem seven : 7 ≤ fermatFactors 12 := by
  have hd : ∀ i, parts i ≠ 1 ∧ parts i ∣ Nat.fermatNumber 12 := by decide +kernel
  have hg : ∀ i j, i ≠ j → Nat.gcd (parts i) (parts j) = 1 := by decide +kernel
  let f := fun i => Nat.minFac (parts i)
  have hi : Function.Injective f := by
    intro i j h
    by_contra hn
    have h₁ : f i ∣ parts i := Nat.minFac_dvd _
    have h₂ : f i ∣ parts j := by rw [h]; exact Nat.minFac_dvd _
    have h₃ := Nat.dvd_gcd h₁ h₂
    rw [hg i j hn] at h₃
    exact (Nat.minFac_prime (hd i).1).ne_one (Nat.eq_one_of_dvd_one h₃)
  have hs : Finset.univ.image f ⊆ (Nat.fermatNumber 12).primeFactors := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (hd i).1,
      dvd_trans (Nat.minFac_dvd _) (hd i).2, by decide +kernel⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem sufficient (n : ℕ) (hn : 12 ≤ n) (h : fermatFactors n < 7) :
    ¬ Monotone fermatFactors := fun hm => (not_lt_of_ge (seven.trans (hm hn))) h

#print axioms seven
#print axioms sufficient
end Batch107
