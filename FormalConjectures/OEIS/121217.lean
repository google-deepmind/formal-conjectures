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

public import FormalConjecturesUtil

/-!
# OEIS A121217

The sequence $a(n)$ is defined by $a(1)=1, a(2)=2, a(3)=3$. For $n > 3$, $a(n)$ is the smallest
positive integer not occurring earlier in the sequence such that $\gcd(a(n), a(n-2)) > 1$.
It is conjectured that this sequence is a permutation of the positive integers.

*References:*
- [OEIS A121217](https://oeis.org/A121217)
-/

@[expose] public section

namespace OeisA121217
/-- The greedy characterization of OEIS A121217. -/
def IsSeq (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 ∧ ∀ n : ℕ, 3 < n →
    IsLeast {m : ℕ | 0 < m ∧ (∀ i : ℕ, 1 ≤ i → i < n → a i ≠ m) ∧
      Nat.gcd m (a (n - 2)) ≠ 1} (a n)

/-- Zumkeller's conjecture that OEIS A121217 is a permutation of the positive integers. -/
@[category research open, AMS 5 11]
theorem is_permutation :
    ∀ a : ℕ → ℕ, IsSeq a → Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

/-- The fourth term of any sequence satisfying the definition is $4$. -/
@[category test, AMS 11]
theorem fourth_term (a : ℕ → ℕ) (h : IsSeq a) : a 4 = 4 := by
  have h4 := h.2.2.2 4 (by decide)
  have hm : (4 : ℕ) ∈ {m : ℕ | 0 < m ∧ (∀ i : ℕ, 1 ≤ i → i < 4 → a i ≠ m) ∧
      Nat.gcd m (a (4 - 2)) ≠ 1} := by
    refine ⟨by decide, ?_, ?_⟩
    · intro i hi hi4
      interval_cases i <;> simp [h.1, h.2.1, h.2.2.1]
    · norm_num [h.2.1]
  have hu : a 4 ≤ 4 := h4.2 hm
  have hl := h4.1
  obtain ⟨hpos, hnew, hgcd⟩ := hl
  by_contra hne
  have hlt : a 4 < 4 := lt_of_le_of_ne hu hne
  have ha : a 4 = 1 ∨ a 4 = 2 ∨ a 4 = 3 := by omega
  rcases ha with ha | ha | ha
  · exact hnew 1 (by decide) (by decide) (h.1.trans ha.symm)
  · exact hnew 2 (by decide) (by decide) (h.2.1.trans ha.symm)
  · exact hnew 3 (by decide) (by decide) (h.2.2.1.trans ha.symm)

end OeisA121217
