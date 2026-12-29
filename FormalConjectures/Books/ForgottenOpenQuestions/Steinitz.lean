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
# The Euclidean Steinitz constant in dimension three

Question 18.1 asks for the sharp value in dimension three. Meng gives an upper
bound of $9/4$ in response to question 18.2.

*References:*
- F. Alderliefste (coord.), [Forgotten open questions](https://hexagonmath.org/2612.07480v1),
  [p. 38, question 18.1](https://hexagonmath.org/pdf/2612.07480v1#page=38).
- Z. Meng, A 9/4 bound for the Euclidean Steinitz constant in dimension three,
  [p. 1](https://hexagonmath.org/pdf/2612.09062v1#page=1).
-/

@[expose] public section

namespace SteinitzThree

/-- A radius for reordering finite zero-sum families in the Euclidean unit ball of dimension three.
One permutation must work for every prefix, including the empty and full prefixes. -/
def isBound (c : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 3)),
    (∀ i, ‖v i‖ ≤ 1) → (∑ i, v i) = 0 →
    ∃ σ : Equiv.Perm (Fin n), ∀ k : ℕ, k ≤ n →
      ‖∑ i : Fin n with i.val < k, v (σ i)‖ ≤ c

@[category API, AMS 52]
theorem isBound_nonneg {c : ℝ} (hc : isBound c) : 0 ≤ c := by
  obtain ⟨σ, hσ⟩ := hc 0 (fun _ ↦ 0) (by simp) (by simp)
  simpa using hσ 0 le_rfl

/-- Is $\sqrt{6}/2$ the least radius such that every finite zero-sum family in the
Euclidean unit ball of $\mathbb{R}^3$ can be ordered with all partial sums in the
closed ball of that radius centered at the origin? -/
@[category research open, question, AMS 52]
theorem steinitz_three : IsLeast {c : ℝ | isBound c} (Real.sqrt 6 / 2) := by
  sorry

end SteinitzThree
