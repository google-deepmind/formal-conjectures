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
# OEIS A395616

Let $a(n)$ be the number of cyclic permutations $\sigma$ of $\mathbb{Z}/2^n\mathbb{Z}$ such that
$\sigma(i+1) \in \{2\sigma(i), 2\sigma(i)+1\}$ for all $i \in \mathbb{Z}/2^n\mathbb{Z}$.
It is conjectured that $a(n) > 0$ for all $n \geq 1$.

*References:*
- [OEIS A395616](https://oeis.org/A395616)
-/

@[expose] public section

namespace OeisA395616

/--
A permutation $\sigma$ of $\mathbb{Z}/2^n\mathbb{Z}$ is cyclic if it consists of a single cycle
of length $2^n$. The condition $\sigma(i+1) \in \{2\sigma(i), 2\sigma(i)+1\}$ defines the
local structure.
-/
@[category research open, AMS 5 11]
theorem conjecture_oeis_a395616 :
    ∀ n : ℕ, 1 ≤ n →
      ∃ σ : Equiv.Perm (ZMod (2 ^ n)),
        (∀ i : ZMod (2 ^ n), σ (i + 1) = 2 * σ i ∨ σ (i + 1) = 2 * σ i + 1) ∧
        σ.IsCycle ∧ σ.support = Finset.univ := by
  sorry

/-- For $n = 1$, the transposition of $0$ and $1$ in $\mathbb{Z}/2\mathbb{Z}$ is a cyclic
permutation satisfying the condition. -/
@[category test, AMS 5 11]
theorem example_n1 :
    ∃ σ : Equiv.Perm (ZMod (2 ^ 1)),
      (∀ i : ZMod (2 ^ 1), σ (i + 1) = 2 * σ i ∨ σ (i + 1) = 2 * σ i + 1) ∧
      σ.IsCycle ∧ σ.support = Finset.univ := by
  refine ⟨Equiv.swap 0 1, ?_, Equiv.Perm.isCycle_swap (by decide), by decide⟩
  decide

end OeisA395616
