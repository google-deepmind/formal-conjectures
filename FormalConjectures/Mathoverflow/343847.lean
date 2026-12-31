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
# Mathoverflow 343847: Two conjectural congruences for Franel numbers

Zhi-Wei Sun conjectured two congruences modulo $p^3$ for weighted sums of Franel numbers,
involving Bernoulli numbers and the Fermat quotient of $2$.

*References:*
- [mathoverflow/343847](https://mathoverflow.net/questions/343847).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- Zhi-Wei Sun, *Congruences for Franel numbers*, Adv. Appl. Math. 51 (2013), 524–535,
  [arXiv:1112.1034](https://arxiv.org/abs/1112.1034).
-/

@[expose] public section

namespace Mathoverflow343847

/-- The Franel number $f_n=\sum_{k=0}^{n}\binom{n}{k}^3$. -/
def franel (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 3

/-- The Fermat quotient $q_p(2)=(2^{p-1}-1)/p$. -/
def fermatQuotientTwo (p : ℕ) : ℚ :=
  ((2 : ℚ) ^ (p - 1) - 1) / p

/-- Congruence of rational numbers modulo $p^3$: their difference is $p^3$ times a rational
number whose denominator is not divisible by $p$. -/
def CongruentModCube (p : ℕ) (x y : ℚ) : Prop :=
  ∃ z : ℚ, ¬ p ∣ z.den ∧ x - y = (p : ℚ) ^ 3 * z

/-- For every odd prime $p$,
$\sum_{k=1}^{p-1}\frac{f_{k-1}}{k\,8^{k-1}}\equiv -p^2 B_{p-3}\pmod{p^3}$. -/
@[category research open, AMS 5 11]
theorem mathoverflow_343847 :
    ∀ p : ℕ, p.Prime → Odd p →
      CongruentModCube p
        (∑ k ∈ Finset.Ico 1 p, (franel (k - 1) : ℚ) / ((k : ℚ) * 8 ^ (k - 1)))
        (-(p : ℚ) ^ 2 * bernoulli (p - 3)) := by
  sorry

/-- For every odd prime $p$,
$\sum_{k=1}^{p-1}\frac{f_k}{k\,8^k}\equiv
3q_p(2)-\frac{3}{2}p\,q_p(2)^2+p^2q_p(2)^3\pmod{p^3}$. -/
@[category research open, AMS 5 11]
theorem mathoverflow_343847.variants.fermat_quotient :
    ∀ p : ℕ, p.Prime → Odd p →
      CongruentModCube p
        (∑ k ∈ Finset.Ico 1 p, (franel k : ℚ) / ((k : ℚ) * 8 ^ k))
        (3 * fermatQuotientTwo p - 3 / 2 * p * fermatQuotientTwo p ^ 2 +
          (p : ℚ) ^ 2 * fermatQuotientTwo p ^ 3) := by
  sorry

end Mathoverflow343847
