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
import FormalConjectures.Wikipedia.SierpinskiNumber

/-! A 24-period cover and the exact missing condition for the extended problem.
The periodicity argument follows the Formal Conjectures authors' proof of
SierpinskiNumber.selfridge_78557 (Apache 2.0, PR 4336). -/

namespace Batch109

set_option maxHeartbeats 1000000 in
theorem member : Nat.IsSierpinskiNumber 271129 := by
  refine ⟨by decide, fun n => ⟨?_, ?_⟩⟩
  · have h : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    nlinarith [h]
  · have table : ∀ i : Fin 24, ∃ d ∈ ([3,5,7,13,17,241] : List ℕ),
        d ∣ 271129 * 2 ^ i.val + 1 := by decide +kernel
    obtain ⟨d,hd,h⟩ := table ⟨n % 24, Nat.mod_lt _ (by decide)⟩
    have period : (2 : ℕ) ^ 24 ≡ 1 [MOD d] := by fin_cases hd <;> decide
    have e : (2 : ℕ) ^ n ≡ 2 ^ (n % 24) [MOD d] := by
      conv_lhs => rw [← Nat.div_add_mod n 24, pow_add, pow_mul]
      simpa only [one_pow, one_mul] using
        Nat.ModEq.mul_right (2 ^ (n % 24)) (period.pow (n / 24))
    have hdvd : d ∣ 271129 * 2 ^ n + 1 :=
      Nat.modEq_zero_iff_dvd.mp (((e.mul_left 271129).add_right 1).trans
        (Nat.modEq_zero_iff_dvd.mpr h))
    have small : 1 < d ∧ d ≤ 241 := by fin_cases hd <;> decide
    have big : 241 < 271129 * 2 ^ n + 1 := by
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      omega
    intro hp
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h1
    · exact small.1.ne' h1
    · exact (small.2.trans_lt big).ne h1

theorem primeMember : Nat.IsSierpinskiNumber 271129 ∧ Nat.Prime 271129 :=
  ⟨member, by norm_num⟩

theorem second_iff :
    IsLeast {k : ℕ | k.IsSierpinskiNumber ∧
      ∃ j : ℕ, j.IsSierpinskiNumber ∧ j < k} 271129 ↔
      ∀ k : ℕ, k.IsSierpinskiNumber → k < 271129 → k = 78557 := by
  have a := SierpinskiNumber.selfridge_78557
  constructor
  · intro h k hk lt
    rcases lt_trichotomy k 78557 with h₁ | h₁ | h₁
    · have h₂ : 271129 ≤ 78557 := h.2 ⟨a,k,hk,h₁⟩
      omega
    · exact h₁
    · exact False.elim (lt.not_ge (h.2 ⟨hk,78557,a,h₁⟩))
  · intro h
    refine ⟨⟨member,78557,a,by decide⟩, ?_⟩
    rintro k ⟨hk,j,hj,hjk⟩
    by_contra hnot
    have hlt : k < 271129 := Nat.lt_of_not_ge hnot
    have ek := h k hk hlt
    have ej := h j hj (hjk.trans hlt)
    omega

#print axioms member
#print axioms primeMember
#print axioms second_iff
end Batch109
