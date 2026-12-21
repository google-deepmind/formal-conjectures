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
-- Prepared with OpenAI ChatGPT. The monotonicity proof follows the upstream
-- PrimorialPrime.isPrimorialPrime_prime_and_infinite_imp (Apache 2.0).
import FormalConjectures.Wikipedia.PrimorialPrime

/-! Infinitude of the union of composite primorial neighbours, split by sign. -/

namespace Batch100
open PrimorialPrime

theorem split :
    {m : ℕ | m.Composite ∧
      ∃ n : ℕ, m = EuclidNumbers.Euclid n ∨ m + 1 = Nat.kthPrimorial n}.Infinite ↔
    {n : ℕ | (EuclidNumbers.Euclid n).Composite}.Infinite ∨
    {m : ℕ | m.Composite ∧ ∃ n : ℕ, m + 1 = Nat.kthPrimorial n}.Infinite := by
  have hmono : StrictMono EuclidNumbers.Euclid := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hpos : 0 < Nat.kthPrimorial k :=
      Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
    have hp2 : 2 ≤ Nat.nth Nat.Prime k := (Nat.prime_nth_prime k).two_le
    rw [euclid_eq_kthPrimorial_add_one, euclid_eq_kthPrimorial_add_one, Nat.kthPrimorial_succ]
    nlinarith
  constructor
  · intro hu
    by_cases ha : {n : ℕ | (EuclidNumbers.Euclid n).Composite}.Infinite
    · exact Or.inl ha
    right
    intro hb
    have hf : {n : ℕ | (EuclidNumbers.Euclid n).Composite}.Finite := Classical.byContradiction ha
    apply hu
    apply ((hf.image EuclidNumbers.Euclid).union hb).subset
    rintro m ⟨hc, n, he | hk⟩
    · subst m
      exact Or.inl ⟨n, hc, rfl⟩
    · exact Or.inr ⟨hc, n, hk⟩
  · rintro (ha | hb)
    · apply (ha.image hmono.injective.injOn).mono
      rintro m ⟨n, hn, rfl⟩
      exact ⟨hn, n, Or.inl rfl⟩
    · apply hb.mono
      rintro m ⟨hc, n, hk⟩
      exact ⟨hc, n, Or.inr hk⟩

#print axioms split
end Batch100
