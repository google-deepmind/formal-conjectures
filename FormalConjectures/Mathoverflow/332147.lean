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
# Mathoverflow 332147: Primes between $n$ and $2n$ with Legendre symbol conditions

Zhi-Wei Sun proposed refinements of Bertrand's postulate in which the prime
$p\in(n,2n)$ satisfies a condition on a Legendre symbol.

*References:*
- [mathoverflow/332147](https://mathoverflow.net/questions/332147).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow332147

/-- For every integer $n>6$, there is a prime $p$ with $n<p<2n$ and
$\left(\frac{-n}{p}\right)=-1$. For prime $p$, the Jacobi symbol is the Legendre symbol. -/
@[category research open, AMS 11]
theorem mathoverflow_332147 :
    ∀ n : ℕ, 6 < n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ p.Prime ∧
      jacobiSym (-(n : ℤ)) p = -1 := by
  sorry

/-- For every integer $n>5$, there is a prime $p$ with $n<p<2n$ and
$\left(\frac{2n}{p}\right)=1$. -/
@[category research open, AMS 11]
theorem mathoverflow_332147.variants.quadratic_residue :
    ∀ n : ℕ, 5 < n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ p.Prime ∧
      jacobiSym (2 * (n : ℤ)) p = 1 := by
  sorry

end Mathoverflow332147
