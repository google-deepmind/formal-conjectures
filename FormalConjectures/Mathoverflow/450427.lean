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
# Mathoverflow 450427: Hamiltonian paths with prescribed endpoints in the prime sum graph

For $n\ge 2$, the prime sum graph on $\{1,\ldots,n\}$ has an edge between distinct vertices
$u$ and $v$ when $u+v$ is prime. Brendan McKay asked for which distinct $a,b\in\{1,\ldots,n\}$
there is a Hamiltonian path from $a$ to $b$; the last and first vertices need not be adjacent.

The following conditions are necessary: if $n$ is odd then $a$ and $b$ are both odd, and if $n$
is even then $a$ and $b$ have opposite parity. Moreover, the cases $n=5$, $\{a,b\}=\{1,3\}$ and
$n=6$, $\{a,b\}=\{1,2\}$ are impossible. McKay conjectured that these conditions are also
sufficient, and verified this up to $n=750$.

This differs from the prime circle conjecture, which asks only for the existence of some
Hamiltonian cycle on $\{1,\ldots,2n\}$, and from the existence of some Hamiltonian path without
prescribed endpoints.

*References:*
- [mathoverflow/450427](https://mathoverflow.net/questions/450427).
- Asked by [*Brendan McKay*](https://mathoverflow.net/users/9025/brendan-mckay).
- [mathoverflow/241569](https://mathoverflow.net/questions/241569).
-/

@[expose] public section

namespace Mathoverflow450427

/-- The prime sum graph on $\{1,\ldots,n\}$, where the vertex $i$ represents the number $i+1$.
Two distinct vertices are adjacent when their sum is prime. -/
def primeSumGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ Nat.Prime ((i : ℕ) + 1 + ((j : ℕ) + 1))
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [Nat.add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- For $n\ge 2$ and distinct $a,b\in\{1,\ldots,n\}$, the prime sum graph has a Hamiltonian path
from $a$ to $b$ if and only if the endpoints satisfy the parity conditions and are not one of
the two exceptional pairs. The ordering is given by a bijection $\sigma$ from positions to
vertices. -/
@[category research open, AMS 5 11]
theorem mathoverflow_450427 :
    ∀ n : ℕ, 2 ≤ n → ∀ a b : Fin n, a ≠ b →
      ((∃ σ : Fin n ≃ Fin n,
          (∀ i : Fin n, i.val = 0 → σ i = a) ∧
          (∀ i : Fin n, i.val + 1 = n → σ i = b) ∧
          ∀ i j : Fin n, j.val = i.val + 1 → (primeSumGraph n).Adj (σ i) (σ j)) ↔
        ((Odd n → Odd (a.val + 1) ∧ Odd (b.val + 1)) ∧
          (Even n → (a.val + 1) % 2 ≠ (b.val + 1) % 2) ∧
          ¬ (n = 5 ∧ ({a.val + 1, b.val + 1} : Set ℕ) = {1, 3}) ∧
          ¬ (n = 6 ∧ ({a.val + 1, b.val + 1} : Set ℕ) = {1, 2}))) := by
  sorry

end Mathoverflow450427
