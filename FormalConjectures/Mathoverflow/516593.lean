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
# Coincidences between Ramsey numbers

*References:*
- [Santi Spadaro, MathOverflow 516593](https://mathoverflow.net/questions/516593)
-/

@[expose] public section

namespace Mathoverflow516593

open SimpleGraph

/--
Write $R(m,n)$ for the least order of a complete graph whose every red-blue edge
colouring has a red $m$-clique or a blue $n$-clique. Are there only finitely many
coincidences $R(m,n)=R(p,q)$ where all four indices are at least three and
$\{m,n\}$ and $\{p,q\}$ are disjoint? We allow equal indices within a pair,
so the known example $R(4,4)=R(3,6)$ is included.
-/
@[category research open, question, AMS 5]
theorem finitely_many_coincidences :
    Set.Finite {t : ℕ × ℕ × ℕ × ℕ |
      let (m, n, p, q) := t
      3 ≤ m ∧ 3 ≤ n ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ m ∧ p ≠ n ∧ q ≠ m ∧ q ≠ n ∧
        classicalRamsey m n = classicalRamsey p q} := by
  sorry

end Mathoverflow516593
