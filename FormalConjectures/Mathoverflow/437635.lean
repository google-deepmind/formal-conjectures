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
# Mathoverflow 437635: Primes of the form $x^2 + p y^2$ with $p$ a smaller prime

Is every prime $q > 5$ of the form $x^2 + p y^2$, where $p < q$ is prime and $x, y$ are integers?

The asker shows that every prime $q \equiv 1 \pmod 3$ has this form with $p = 3$, using the
representation of such primes by the Eisenstein form $x^2 + xy + y^2$, and that similar arguments
with other forms cover at least half of all odd primes. The prime $3 = 1^2 + 2 \cdot 1^2$ works,
but $5$ does not, since $5 - 2y^2$ and $5 - 3y^2$ are never squares for a prime $p < 5$. A comment
reports that every prime $q$ with $5 < q \leq 10^6$ has such a representation.

*References:*
- [mathoverflow/437635](https://mathoverflow.net/questions/437635).
-/

@[expose] public section

namespace Mathoverflow437635

/-- Is every prime $q > 5$ equal to $x^2 + p y^2$ for some prime $p < q$ and integers $x, y$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_437635 :
    ∀ q : ℕ, q.Prime → 5 < q →
      ∃ p : ℕ, p.Prime ∧ p < q ∧ ∃ x y : ℤ, x ^ 2 + p * y ^ 2 = q := by
  sorry

end Mathoverflow437635
