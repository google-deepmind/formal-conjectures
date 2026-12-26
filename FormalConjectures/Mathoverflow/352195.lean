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
# Mathoverflow 352195: Density of quadratic nonresidues modulo the corresponding prime

Let $p_n$ be the $n$-th prime, with $p_1=2$, and let $S$ be the set of positive integers
$n$ such that $n$ is a quadratic nonresidue modulo $p_n$. Zhi-Wei Sun conjectured that $S$
has asymptotic density $1/2$.

*References:*
- [mathoverflow/352195](https://mathoverflow.net/questions/352195).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A332021](https://oeis.org/A332021).
- [OEIS A332020](https://oeis.org/A332020).
-/

@[expose] public section

namespace Mathoverflow352195

/-- The set of positive integers $n$ that are quadratic nonresidues modulo the $n$-th prime
has asymptotic density $1/2$. Here `Nat.nth Nat.Prime` is indexed from zero. -/
@[category research open, AMS 11]
theorem mathoverflow_352195 :
    Filter.Tendsto
      (fun N : ℕ =>
        ({n : ℕ | 0 < n ∧ n ≤ N ∧
          ¬ IsSquare (n : ZMod (Nat.nth Nat.Prime (n - 1)))}.ncard : ℝ) / N)
      Filter.atTop (nhds (1 / 2)) := by
  sorry

end Mathoverflow352195
