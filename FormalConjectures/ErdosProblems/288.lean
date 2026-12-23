/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 288

*Reference:* [erdosproblems.com/288](https://www.erdosproblems.com/288)
-/

@[expose] public section

namespace Erdos288

/-- Ordered families of $k$ nonempty intervals whose reciprocal sums add to
a positive integer. This uses exactly the predicate of the $k$-interval variant. -/
def integralFamilies (k : ℕ) : Set (Fin k → ℕ+ × ℕ+) :=
  {I | ∀ j, (I j).1 ≤ (I j).2 ∧
    ∃ n : ℕ+, (∑ j : Fin k, ∑ m ∈ Set.Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n}

/-- Padding with the singleton interval $[1,1]$ adds one to the sum. Deleting
the first interval then recovers the original ordered family. -/
@[category API, AMS 11]
theorem finite_of_succ {k : ℕ} (hk : 0 < k) (h : (integralFamilies (k + 1)).Finite) :
    (integralFamilies k).Finite := by
  apply (h.image (fun (J : Fin (k+1) → ℕ+ × ℕ+) (i : Fin k) ↦ J i.succ)).subset
  intro I hI
  obtain ⟨n, hn⟩ := (hI ⟨0, hk⟩).2
  refine ⟨Fin.cons (α := fun _ ↦ ℕ+ × ℕ+) (1, 1) I, ?_, ?_⟩
  · intro j
    constructor
    · cases j using Fin.cases with
      | zero => simp
      | succ i => simpa using (hI i).1
    · refine ⟨1 + n, ?_⟩
      simpa [Fin.sum_univ_succ] using hn
  · funext i
    simp

/-- Finiteness for some number of intervals greater than two is equivalent
to finiteness for three intervals. -/
@[category API, AMS 11]
theorem exists_gt_two_iff_three :
    (∃ k > 2, (integralFamilies k).Finite) ↔ (integralFamilies 3).Finite := by
  refine ⟨?_, fun h ↦ ⟨3, by decide, h⟩⟩
  rintro ⟨k, hk, h⟩
  change 3 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih => exact ih (finite_of_succ (by omega) h)

/--
Is it true that there are only finitely many pairs of intervals $I_1$, $I_2$ such that
$$
\sum_{n_1 \in I_1} \frac{1}{n_1} + \sum_{n_2 \in I_2} \frac{1}{n_2} \in \mathbb{N}?
$$
-/
@[category research open, question, AMS 11]
theorem erdos_288 : (integralFamilies 2).Finite := by
  sorry

/--
This is still open even if $|I_2| = 1$.
-/
@[category research open, question, AMS 11]
theorem erdos_288.variants.i2_card_eq_1 : Set.Finite { (I, n₂) : (ℕ+ × ℕ+) × ℕ+ |
    I.1 ≤ I.2 ∧ ∃ n : ℕ+, ∑ n₁ ∈ Set.Icc I.1 I.2, (n₁⁻¹ : ℚ) + (n₂⁻¹ : ℚ) = n } := by
  sorry

/--
It is perhaps true with two intervals replaced by any $k$ intervals.
-/
@[category research open, question, AMS 11]
theorem erdos_288.variants.k_intervals : ∀ k, (integralFamilies k).Finite := by
  sorry

/--
Is there some $k > 2$ for which only finitely many ordered families of $k$ intervals
satisfy this condition? By `exists_gt_two_iff_three`, this is equivalent to the case $k=3$.
-/
@[category research open, question, AMS 11]
theorem erdos_288.variants.exists_k_gt_2 :
    ∃ k > 2, (integralFamilies k).Finite := by
  sorry

end Erdos288
