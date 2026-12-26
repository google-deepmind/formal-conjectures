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
# Mathoverflow 301039: Primitive roots that are sums of two central binomial coefficients

Zhi-Wei Sun asked whether every odd prime $p$ has a primitive root $g<p$ that is the sum of
two central binomial coefficients $\binom{2k}{k}+\binom{2m}{m}$, with $k,m\ge 0$.
The sum is taken in the integers, not modulo $p$. Sun also suggested the analogous question
for sums of two Catalan numbers.

*References:*
- [mathoverflow/301039](https://mathoverflow.net/questions/301039).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A305030](https://oeis.org/A305030).
- [Z.-W. Sun, New observations on primitive roots modulo primes](https://arxiv.org/abs/1405.0290).
-/

@[expose] public section

namespace Mathoverflow301039

/-- Does every odd prime $p$ have a primitive root $g<p$ equal to the sum of two central
binomial coefficients? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_301039 :
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k m : ℕ,
      Nat.centralBinom k + Nat.centralBinom m < p ∧
      orderOf ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) = p - 1 := by
  sorry

/-- Does every odd prime $p$ have a primitive root $g<p$ equal to the sum of two Catalan
numbers? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_301039.variants.catalan :
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k m : ℕ,
      catalan k + catalan m < p ∧
      orderOf ((catalan k + catalan m : ℕ) : ZMod p) = p - 1 := by
  sorry

end Mathoverflow301039
