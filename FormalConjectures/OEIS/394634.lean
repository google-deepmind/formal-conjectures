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
# OEIS A394634

Let $S_k = \{ \binom{k}{i} \mid 0 \leq i \leq k \}$ be the set of distinct entries in the $k$-th row
of Pascal's triangle. A divisibility chain of length $r$ is a sequence of distinct elements
$x_1, x_2, \dots, x_r$ in $S_k$ such that $x_1 \mid x_2 \mid \dots \mid x_r$.
Let $L(k)$ be the maximum length of such a chain.
The sequence $a(n)$ is defined as the least $k \geq 0$ such that $L(k) = n$.
It is conjectured that such a $k$ exists for every $n \geq 1$.

*References:*
- [OEIS A394634](https://oeis.org/A394634)
-/

@[expose] public section

namespace OeisA394634

/-- The set of distinct entries in the $k$-th row of Pascal's triangle. -/
def rowEntries (k : ℕ) : Finset ℕ := Finset.image (fun i => Nat.choose k i) (Finset.range (k + 1))

/-- Row `k` of Pascal's triangle has a divisibility chain of length `r`: there are `r` distinct
entries $x_0, \dots, x_{r-1}$ of the row with $x_j \mid x_{j+1}$ for each $j$. -/
def HasChain (k r : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Function.Injective (fun j : Fin r => f j) ∧
    (∀ j < r, f j ∈ rowEntries k) ∧ (∀ j, j + 1 < r → f j ∣ f (j + 1))

/-- The maximum length of a divisibility chain among the distinct entries of row `k`. -/
noncomputable def L (k : ℕ) : ℕ := sSup {r : ℕ | HasChain k r}

/--
Conjecture: for every $n \geq 1$ there is a row $k$ of Pascal's triangle whose longest
divisibility chain of distinct entries has length exactly $n$.
-/
@[category research open, AMS 5 11]
theorem conjecture_oeis_a394634 : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, L k = n := by
  sorry

end OeisA394634
