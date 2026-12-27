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
# Mathoverflow 308207: Primes of the form $(pq)^2\pm(p^2+q^2)$

The asker observed that for $(p,q)=(3,29)$ and $(3,7)$, both
$(pq)^2+p^2+q^2$ and $(pq)^2-p^2-q^2$ are prime, and asked whether there are infinitely many
such pairs of distinct primes. A congruence modulo $3$ reduces the problem to the case where
one of $p$ and $q$ is $3$, up to finitely many exceptions.

*References:*
- [mathoverflow/308207](https://mathoverflow.net/questions/308207).
- [OEIS A079796](https://oeis.org/A079796).
-/

@[expose] public section

namespace Mathoverflow308207

/-- Are there infinitely many pairs of distinct primes $p,q$ such that both
$(pq)^2+p^2+q^2$ and $(pq)^2-p^2-q^2$ are prime? -/
@[category research open, question, AMS 11]
theorem mathoverflow_308207 :
    {x : ℕ × ℕ | x.1.Prime ∧ x.2.Prime ∧ x.1 ≠ x.2 ∧
      Nat.Prime ((x.1 * x.2) ^ 2 + x.1 ^ 2 + x.2 ^ 2) ∧
      ∃ r : ℕ, r.Prime ∧ r + x.1 ^ 2 + x.2 ^ 2 = (x.1 * x.2) ^ 2}.Infinite := by
  sorry

end Mathoverflow308207
