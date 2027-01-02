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
# Mathoverflow 512119

For every positive integer $M$, is there a nonconstant polynomial
$$f(x) = 1 + \sum_{i=1}^{M} a_i x^i, \qquad a_i \in \{0, 1, \ldots, M\},$$
such that $f(1), f(2), \ldots, f(M)$ are all prime?

*References:*
- [mathoverflow/512119](https://mathoverflow.net/questions/512119), asked by user
  [*Caelinya*](https://mathoverflow.net/users/593245/caelinya).
-/

@[expose] public section

namespace Mathoverflow512119

/-- For every positive integer $M$, is there a nonconstant integer polynomial $f$ of degree at
most $M$, with constant term $1$ and all nonconstant coefficients between $0$ and $M$, such that
$f(x)$ is prime for every integer $x$ with $1 \le x \le M$? -/
@[category research open, question, AMS 11 12]
theorem mathoverflow_512119 :
    ∀ M : ℕ, 0 < M → ∃ f : Polynomial ℤ,
      f.natDegree ≤ M ∧ f.coeff 0 = 1 ∧
      (∀ i : ℕ, 1 ≤ i → 0 ≤ f.coeff i ∧ f.coeff i ≤ M) ∧
      (∃ i : ℕ, 1 ≤ i ∧ f.coeff i ≠ 0) ∧
      ∀ x : ℕ, 1 ≤ x → x ≤ M → Nat.Prime (f.eval (x : ℤ)).toNat := by
  sorry

end Mathoverflow512119
