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
# Mathoverflow 491655: Congruences for polynomials generalizing Apéry numbers

Zhi-Wei Sun introduced the polynomials
$a_n(x)=\sum_{i,j=0}^n\binom ni^2\binom nj^2\binom{i+j}ix^{i+j}$ and conjectured congruences
for sums of $a_n(2)$ over $0\le n<p$.

*References:*
- [mathoverflow/491655](https://mathoverflow.net/questions/491655).
- [arXiv:2505.02767](https://arxiv.org/abs/2505.02767), Conjecture 4.7.
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow491655

/-- The value $a_n(2)=\sum_{i,j=0}^n\binom ni^2\binom nj^2\binom{i+j}i2^{i+j}$. -/
def a (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    ((n.choose i : ℤ) ^ 2 * (n.choose j : ℤ) ^ 2 * ((i + j).choose i : ℤ) * 2 ^ (i + j))

/-- Let $p$ be an odd prime and $S=\sum_{n=0}^{p-1}a_n(2)$. Then, modulo $p^2$,
$S\equiv4x^2-2p$ if $p\equiv1,9\pmod{20}$ and $p=x^2+5y^2$;
$S\equiv2x^2-2p$ if $p\equiv3,7\pmod{20}$ and $2p=x^2+5y^2$; and
$S\equiv0$ if $p\equiv11,13,17,19\pmod{20}$. -/
@[category research open, AMS 11]
theorem mathoverflow_491655 :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      let S : ℤ := ∑ n ∈ Finset.range p, a n
      (∀ x y : ℤ, (p % 20 = 1 ∨ p % 20 = 9) → (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
        Int.ModEq ((p : ℤ) ^ 2) S (4 * x ^ 2 - 2 * p)) ∧
      (∀ x y : ℤ, (p % 20 = 3 ∨ p % 20 = 7) → 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
        Int.ModEq ((p : ℤ) ^ 2) S (2 * x ^ 2 - 2 * p)) ∧
      ((p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) →
        Int.ModEq ((p : ℤ) ^ 2) S 0) := by
  sorry

/-- If $p$ is an odd prime with $p\equiv1,3,7,9\pmod{20}$, then
$\sum_{n=0}^{p-1}(8n+5)a_n(2)\equiv0\pmod p$. -/
@[category research open, AMS 11]
theorem mathoverflow_491655.variants.weighted :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (p % 20 = 1 ∨ p % 20 = 3 ∨ p % 20 = 7 ∨ p % 20 = 9) →
      Int.ModEq (p : ℤ) (∑ n ∈ Finset.range p, (8 * (n : ℤ) + 5) * a n) 0 := by
  sorry

end Mathoverflow491655
