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
import FormalConjectures.Wikipedia.Lemoine

/-! The Lemoine extension forces a nontrivial shift and implies the ordinary conjecture. -/

namespace Batch087

open Lemoine

theorem shift (p q r a : ℕ) (hp : OddPrime p) (hq : OddPrime q) (hr : OddPrime r)
    (h : 2 + p * q = 2 ^ a + r) : 2 ≤ a := by
  have po := hp.2.odd_of_ne_two hp.1
  have qo := hq.2.odd_of_ne_two hq.1
  have ro := hr.2.odd_of_ne_two hr.1
  by_contra hf
  have ha : a ≤ 1 := by omega
  interval_cases a
  · obtain ⟨i, hi⟩ := po.mul qo
    obtain ⟨j, hj⟩ := ro
    simp only [pow_zero] at h
    omega
  · rw [pow_one] at h
    have eq : r = p * q := by omega
    have hd : p ∣ r := by rw [eq]; exact dvd_mul_right p q
    rcases (Nat.dvd_prime hr.2).mp hd with he | he
    · exact hp.2.ne_one he
    · have hlt : p * 1 < p * q := Nat.mul_lt_mul_of_pos_left hq.2.one_lt hp.2.pos
      omega

theorem ordinary_of_extension
    (ext : ∀ n : ℕ, 8 < n → Odd n →
      ∃ (p q r s a b : ℕ), OddPrime p ∧ OddPrime q ∧ OddPrime r ∧ OddPrime s ∧
        p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s)
    (n : ℕ) (hn : 6 < n) (ho : Odd n) :
    ∃ (p q : ℕ), p.Prime ∧ q.Prime ∧ p + 2 * q = n := by
  by_cases h : 8 < n
  · obtain ⟨p, q, _, _, _, _, hp, hq, _, _, he, _⟩ := ext n h ho
    exact ⟨p, q, hp.2, hq.2, he⟩
  · obtain ⟨k, hk⟩ := ho
    have he : n = 7 := by omega
    rw [he]
    exact isLemoineSum_seven

#print axioms shift
#print axioms ordinary_of_extension

end Batch087
