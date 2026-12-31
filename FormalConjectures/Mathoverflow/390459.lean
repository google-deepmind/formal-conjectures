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
# Mathoverflow 390459: Positive integers as a quadratic polynomial plus a power of two

Is there an integer-valued quadratic polynomial $P(x,y)$ in two variables such that
$$\{P(x,y)+2^k : x,y\in\mathbb Z,\ k\in\mathbb N\}=\mathbb Z^+,$$
where $\mathbb N$ includes $0$? A polynomial is integer-valued if it takes integer values at
all integer pairs. A second question asks whether every positive integer has the specific form
$x(3x+1)/2+y(7y+1)/2+2^k$.

The value $8558169401$ was reported as a counterexample to the second question, but a later
comment on the question gives representations of it, for example
$(x,y,k)=(51199,-36356,1)$.

*References:*
- [mathoverflow/390459](https://mathoverflow.net/questions/390459).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A343503](https://oeis.org/A343503).
-/

@[expose] public section

namespace Mathoverflow390459

/-- Is there a quadratic polynomial $P$ in two variables, integer-valued on $\mathbb Z^2$,
such that the values $P(x,y)+2^k$ are exactly the positive integers? -/
@[category research open, question, AMS 11]
theorem mathoverflow_390459 :
    ∃ P : MvPolynomial (Fin 2) ℚ, P.totalDegree = 2 ∧
      (∀ x y : ℤ, ∃ z : ℤ, MvPolynomial.eval ![(x : ℚ), (y : ℚ)] P = z) ∧
      {v : ℚ | ∃ x y : ℤ, ∃ k : ℕ,
        v = MvPolynomial.eval ![(x : ℚ), (y : ℚ)] P + 2 ^ k} =
      {v : ℚ | ∃ n : ℕ, 0 < n ∧ v = n} := by
  sorry

/-- Can every positive integer be written as $x(3x+1)/2+y(7y+1)/2+2^k$ with
$x,y\in\mathbb Z$ and $k\in\mathbb N$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_390459.variants.specific :
    ∀ n : ℕ, 0 < n → ∃ x y : ℤ, ∃ k : ℕ,
      (n : ℚ) = (x : ℚ) * (3 * x + 1) / 2 + (y : ℚ) * (7 * y + 1) / 2 + 2 ^ k := by
  sorry

end Mathoverflow390459
