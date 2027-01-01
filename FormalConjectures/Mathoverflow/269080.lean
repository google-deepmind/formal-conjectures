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
# Mathoverflow 269080: Is every powerful number the sum of a powerful number and a prime?

A positive integer $n$ is powerful if $p^2 \mid n$ whenever a prime $p$ divides $n$.
Equivalently, $n = a^2 b^3$ for positive integers $a$ and $b$. By convention $1$ is powerful.

Paparella conjectured that every powerful integer $n > 1$ is the sum of a powerful number and
a prime.

The conjecture has been checked for all powerful numbers up to $10^{12}$. It is similar in
spirit to Goldbach's conjecture, and the Hardy--Littlewood conjecture that every sufficiently
large non-square is the sum of a square and a prime would settle the claim for all sufficiently
large non-square powerful numbers, since every positive square is powerful. The powerful numbers
that are squares, and the finitely many small non-square powerful numbers, would still need a
separate argument.

*References:*
- [mathoverflow/269080](https://mathoverflow.net/questions/269080).
-/

@[expose] public section

namespace Mathoverflow269080

/-- Paparella's conjecture: every powerful integer $n > 1$ is the sum of a powerful number and
a prime. -/
@[category research open, AMS 11]
theorem mathoverflow_269080 :
    ∀ n : ℕ, 1 < n → n.Powerful →
      ∃ m p : ℕ, m.Powerful ∧ p.Prime ∧ n = m + p := by
  sorry

end Mathoverflow269080
