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
# OEIS A372652

Let $n \geq 1$. We consider permutations $p$ of $\{1, 2, \dots, 2n\}$. We define the sum
$S(n, p) = \sum_{i=0}^{n-1} p(2i+1)^{p(2i+2)}$. It is conjectured that for every $n \geq 1$, there
exists a permutation $p$ such that $S(n, p)$ is a perfect square.

*References:*
- [OEIS A372652](https://oeis.org/A372652)
-/

@[expose] public section

namespace OeisA372652

/-- A permutation $p$ of $\{1, \dots, 2n\}$ is "good" for $n$ if the sum
$\sum_{i=0}^{n-1} p(2i+1)^{p(2i+2)}$ is a perfect square. -/
def IsGood (n : ℕ) : Prop :=
  ∃ (p : Equiv.Perm (Fin (2 * n))), ∃ (m : ℕ),
    (∑ i : Fin n, ((p ⟨2 * i.1, by omega⟩).val + 1) ^ ((p ⟨2 * i.1 + 1, by omega⟩).val + 1)) = m ^ 2

/-- It is conjectured that for every $n \geq 1$, there exists a permutation of $\{1, \dots, 2n\}$
such that the associated sum of powers is a perfect square. -/
@[category research open, AMS 11]
theorem exists_square_power_sum_permutation : ∀ n : ℕ, 1 ≤ n → IsGood n := by
  sorry

/-- Verification for $n=1$: The set is $\{1, 2\}$.
The permutations are $(1, 2)$ and $(2, 1)$.
Sum for $(1, 2)$ is $1^2 = 1 = 1^2$.
Sum for $(2, 1)$ is $2^1 = 2$ (not a square). -/
@[category test, AMS 11]
theorem n_one_is_good : IsGood 1 := by
  refine ⟨Equiv.refl (Fin 2), 1, ?_⟩
  decide

end OeisA372652
