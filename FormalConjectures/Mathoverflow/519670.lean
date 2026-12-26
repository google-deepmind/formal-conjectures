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
# Mathoverflow 519670: Chen-type representations of primorials with large semiprime factors

Let $p_n$ be the $n$-th prime, with $p_1=2$, and let $P_n=p_n\#$ be the product of the primes
up to $p_n$. The source considers a primorial analogue of Chen's theorem.
The weak form asserts that for every $n\ge 4$ there are primes $p,q,r$ with $q,r>p_n$ and
$P_n=p+qr$. The strong form asserts that for every $n\ge 4$ there are primes $q,r>p_n$ with
$1<P_n-qr<p_{n+1}^2$. The strong form implies the weak form.

*References:*
- [mathoverflow/519670](https://mathoverflow.net/questions/519670).
- Asked by [*Luan Neves*](https://mathoverflow.net/users/606129/luan-neves).
-/

@[expose] public section

namespace Mathoverflow519670

/-- The $n$-th prime, indexed so that $p_1=2$. -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- For every $n\ge 4$, there exist primes $q,r>p_n$ such that
$1<P_n-qr<p_{n+1}^2$. -/
@[category research open, AMS 11]
theorem mathoverflow_519670 :
    ∀ n : ℕ, 4 ≤ n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p n < q ∧ p n < r ∧
      q * r + 1 < primorial (p n) ∧ primorial (p n) - q * r < p (n + 1) ^ 2 := by
  sorry

/-- For every $n\ge 4$, there exist primes $t,q,r$ with $q,r>p_n$ such that
$P_n=t+qr$. -/
@[category research open, AMS 11]
theorem mathoverflow_519670.variants.weak :
    ∀ n : ℕ, 4 ≤ n → ∃ t q r : ℕ, t.Prime ∧ q.Prime ∧ r.Prime ∧
      p n < q ∧ p n < r ∧
      primorial (p n) = t + q * r := by
  sorry

end Mathoverflow519670
