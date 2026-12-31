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
# Mathoverflow 316298: Representations as $x^2+y^2+\varphi(z^2)$

Let $\varphi$ be Euler's totient function. Zhi-Wei Sun asked whether every positive integer
$n$ can be written as $x^2+y^2+\varphi(z^2)$ with nonnegative integers $x,y$ and a positive
integer $z$. He also conjectured a stronger version in which $x\le y$ and at least one of
$y$ and $z$ is prime, for every $n>1$.

*References:*
- [mathoverflow/316298](https://mathoverflow.net/questions/316298).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A262311](https://oeis.org/A262311).
-/

@[expose] public section

namespace Mathoverflow316298

/-- Can every positive integer $n$ be written as $x^2+y^2+\varphi(z^2)$ with
$x,y\ge 0$ and $z>0$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_316298 :
    ∀ n : ℕ, 0 < n → ∃ x y z : ℕ, 0 < z ∧
      n = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2) := by
  sorry

/-- Every integer $n>1$ can be written as $x^2+y^2+\varphi(z^2)$ with $0\le x\le y$,
$z>0$, and $y$ or $z$ prime. -/
@[category research open, AMS 11]
theorem mathoverflow_316298.variants.prime :
    ∀ n : ℕ, 1 < n → ∃ x y z : ℕ, x ≤ y ∧ 0 < z ∧ (y.Prime ∨ z.Prime) ∧
      n = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2) := by
  sorry

end Mathoverflow316298
