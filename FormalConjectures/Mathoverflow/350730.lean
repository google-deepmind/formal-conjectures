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
# Mathoverflow 350730: Primitive roots as products of Fibonacci or Lucas numbers

Let $F_k$ be the Fibonacci sequence, with $F_0=0$ and $F_1=1$, and let $L_k$ be the Lucas
sequence, with $L_0=2$ and $L_1=1$. Zhi-Wei Sun conjectured that every prime has a primitive
root that is a product of two Fibonacci numbers, and one that is a product of two Lucas numbers.

*References:*
- [mathoverflow/350730](https://mathoverflow.net/questions/350730).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A331506](https://oeis.org/A331506).
- Zhi-Wei Sun, *New observations on primitive roots modulo primes*,
  [arXiv:1405.0290](https://arxiv.org/abs/1405.0290), Conjecture 3.6.
-/

@[expose] public section

namespace Mathoverflow350730

/-- For every prime $p$, there are Fibonacci numbers $F_k,F_m$ such that $F_kF_m<p$ and
$F_kF_m$ is a primitive root modulo $p$. -/
@[category research open, AMS 11]
theorem mathoverflow_350730 :
    ∀ p : ℕ, p.Prime → ∃ k m : ℕ,
      Nat.fib k * Nat.fib m < p ∧
      orderOf ((Nat.fib k * Nat.fib m : ℕ) : ZMod p) = p - 1 := by
  sorry

/-- For every prime $p$, there are Lucas numbers $L_k,L_m$ such that $L_kL_m<p$ and
$L_kL_m$ is a primitive root modulo $p$. -/
@[category research open, AMS 11]
theorem mathoverflow_350730.variants.lucas :
    ∀ p : ℕ, p.Prime → ∃ k m : ℕ,
      lucasNumber k * lucasNumber m < (p : ℤ) ∧
      orderOf ((lucasNumber k * lucasNumber m : ℤ) : ZMod p) = p - 1 := by
  sorry

/-- The stronger conjecture: every prime $p$ has a primitive root $g<p$ such that $g$,
$g/2$, or $g/3$ is a Fibonacci number. -/
@[category research open, AMS 11]
theorem mathoverflow_350730.variants.strong :
    ∀ p : ℕ, p.Prime → ∃ g m : ℕ, g < p ∧ orderOf (g : ZMod p) = p - 1 ∧
      (g = Nat.fib m ∨ g = 2 * Nat.fib m ∨ g = 3 * Nat.fib m) := by
  sorry

end Mathoverflow350730
