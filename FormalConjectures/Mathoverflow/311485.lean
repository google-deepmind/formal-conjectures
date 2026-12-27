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
# Mathoverflow 311485: Irrationality of sums of reciprocals of irreducible polynomials

Let $f \in \mathbb{Z}[x]$ be an irreducible polynomial of degree at least $2$. This file asks
whether
$$\sum_{n=1}^{\infty} \frac{1}{f(n)}$$
is always irrational.

Such a polynomial has no rational roots, so none of the denominators vanishes. The series
converges absolutely because the degree is at least $2$.

*References:*
- [mathoverflow/311485](https://mathoverflow.net/questions/311485).
- Asked by [*ililiil*](https://mathoverflow.net/users/128983/ililiil).
-/

@[expose] public section

namespace Mathoverflow311485

/-- For every irreducible $f \in \mathbb{Z}[x]$ of degree at least $2$, is
$\sum_{n=1}^{\infty} 1/f(n)$ irrational? -/
@[category research open, question, AMS 11]
theorem mathoverflow_311485 :
    ∀ f : Polynomial ℤ, Irreducible f → 2 ≤ f.natDegree →
      Irrational (∑' n : ℕ, 1 / Polynomial.aeval ((n + 1 : ℕ) : ℝ) f) := by
  sorry

end Mathoverflow311485
