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
import FormalConjectures.Wikipedia.HyperperfectNumber

/-! Compatibility tests for three hyperperfect number questions. -/

namespace Batch081

open HyperperfectNumber

theorem parameter_lt {k n : ℕ} (h : IsHyperperfect k n) : k < n := by
  obtain ⟨_, hn, he⟩ := h
  set t := (∑ d ∈ n.properDivisors, d) - 1
  have ht : 0 < t := by
    by_contra! h0
    rw [show t = 0 by omega, Nat.mul_zero] at he
    omega
  have hle : k ≤ k * t := by
    simpa using Nat.mul_le_mul_left k (show 1 ≤ t from ht)
  omega

theorem infinitely_many_of_unbounded
    (h : ∀ B : ℕ, ∃ k n, B < k ∧ IsHyperperfect k n) :
    {n : ℕ | ∃ k ≥ 2, IsHyperperfect k n}.Infinite := by
  intro hf
  obtain ⟨B, hB⟩ := hf.bddAbove
  obtain ⟨k, n, hk, hn⟩ := h (B + 1)
  have hu : n ≤ B := hB (show n ∈ {m : ℕ | ∃ j ≥ 2, IsHyperperfect j m}
    from ⟨k, by omega, hn⟩)
  have hl := parameter_lt hn
  omega

theorem infinitely_many_of_minoli_bear (h : ∀ k ≥ 1, ∃ n, IsHyperperfect k n) :
    {n : ℕ | ∃ k ≥ 2, IsHyperperfect k n}.Infinite := by
  apply infinitely_many_of_unbounded
  intro B
  obtain ⟨n, hn⟩ := h (B + 1) (by omega)
  exact ⟨B + 1, n, by omega, hn⟩

theorem incompatible
    (hm : ∀ {k n : ℕ}, Odd k → 1 < k → IsHyperperfect k n →
      ((3 * k + 1) / 2).Prime ∧ (3 * k + 4).Prime ∧ n = ((3 * k + 1) / 2) ^ 2 * (3 * k + 4)) :
    ¬ (∀ k ≥ 1, ∃ n, IsHyperperfect k n) := by
  intro hb
  obtain ⟨n, hn⟩ := hb 5 (by decide)
  exact (by decide : ¬ Nat.Prime 8) (hm (k := 5) (by decide) (by decide) hn).1

#print axioms parameter_lt
#print axioms infinitely_many_of_unbounded
#print axioms infinitely_many_of_minoli_bear
#print axioms incompatible
end Batch081
