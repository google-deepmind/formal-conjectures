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
# Mathoverflow 515124: Variants of the Alaoglu–Erdős formula and highly abundant numbers

A positive integer $N$ is highly abundant if $\sigma(N)>\sigma(m)$ for every positive integer
$m<N$, where $\sigma$ is the sum-of-divisors function. The source defines three variants of the
Alaoglu–Erdős exponent formula for colossally abundant numbers:
$$\Phi_1(n)=\prod_{p\le n}p^{\left\lfloor\log_p\left(\frac{n}{p^{1/p}-1}\right)\right\rfloor-1},$$
$$\Phi_2(n)=\prod_{p\le n}p^{\lfloor\log_p(\frac{n}{p^{1/(p-1)}-1})\rfloor-1},$$
$$\Phi_3(n)=\prod_{p\le n}p^{\lfloor\log_p(\frac{n(p-1)}{p(p^{1/p}-1)})\rfloor-1}.$$
It asks whether each construction always produces a highly abundant number.

*References:*
- [mathoverflow/515124](https://mathoverflow.net/questions/515124).
- Asked by [*José Damián Espinosa*](https://mathoverflow.net/users/571335).
-/

@[expose] public section

namespace Mathoverflow515124

/-- The argument of the logarithm in the exponent of $p$, for the three constructions
indexed by $0$, $1$ and $2$. -/
noncomputable def arg (i : Fin 3) (n p : ℕ) : ℝ :=
  if i = 0 then (n : ℝ) / ((p : ℝ) ^ (1 / (p : ℝ)) - 1)
  else if i = 1 then (n : ℝ) / ((p : ℝ) ^ (1 / ((p : ℝ) - 1)) - 1)
  else (n : ℝ) * ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ (1 / (p : ℝ)) - 1))

/-- The product over primes $p\le n$ of $p^{\lfloor\log_p(\operatorname{arg})\rfloor-1}$,
computed in $\mathbb{Q}$ so that the integer exponents are used without truncation. -/
noncomputable def Phi (i : Fin 3) (n : ℕ) : ℚ :=
  ∏ p ∈ Nat.primesLE n, (p : ℚ) ^ (⌊Real.logb (p : ℝ) (arg i n p)⌋ - 1 : ℤ)

/-- The rational number $q$ is a highly abundant positive integer. -/
def IsHighlyAbundant (q : ℚ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ (N : ℚ) = q ∧
    ∀ m : ℕ, 0 < m → m < N →
      ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 N

/-- For every positive integer $n$, do all three constructions produce highly abundant
numbers? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515124 :
    ∀ i : Fin 3, ∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi i n) := by
  sorry

/-- Does the first construction produce a highly abundant number for every $n\ge 1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515124.variants.first :
    ∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi 0 n) := by
  sorry

/-- Does the second construction produce a highly abundant number for every $n\ge 1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515124.variants.second :
    ∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi 1 n) := by
  sorry

/-- Does the third construction produce a highly abundant number for every $n\ge 1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515124.variants.third :
    ∀ n : ℕ, 1 ≤ n → IsHighlyAbundant (Phi 2 n) := by
  sorry

end Mathoverflow515124
