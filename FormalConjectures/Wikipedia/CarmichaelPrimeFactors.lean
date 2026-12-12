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
# Carmichael numbers with a fixed number of prime factors

A Carmichael number is a composite $n$ with $a^n \equiv a \pmod n$ for all $a$. Such a number is
squarefree with at least three prime factors. It is open whether, for a fixed $R \ge 3$, there are
infinitely many Carmichael numbers with exactly $R$ prime factors. It is not even known that one
exists for every $R$. Chernick showed that Dickson's conjecture would give an infinite family for
every $R$. Granville and Pomerance conjectured the order of growth of the count.

*References:*
- [Wikipedia: Carmichael number](https://en.wikipedia.org/wiki/Carmichael_number)
- J. Chernick, *On Fermat's simple theorem*, Bull. Amer. Math. Soc. **45** (1939), 269--274,
  [doi:10.1090/S0002-9904-1939-06953-X](https://doi.org/10.1090/S0002-9904-1939-06953-X)
- A. Granville and C. Pomerance, *Two contradictory conjectures concerning Carmichael numbers*,
  Math. Comp. **71** (2002), 883--908,
  [doi:10.1090/S0025-5718-01-01355-2](https://doi.org/10.1090/S0025-5718-01-01355-2)
- T. Wright, *Factors of Carmichael numbers and an even weaker $k$-tuples conjecture*,
  Bull. Aust. Math. Soc. **99** (2019), 376--384,
  [doi:10.1017/S0004972719000133](https://doi.org/10.1017/S0004972719000133)
- D. Larsen and T. Wright, *Carmichael numbers with a specified number of prime factors*,
  [arXiv:2510.16632](https://arxiv.org/abs/2510.16632)
-/

@[expose] public section

open Filter Real
open scoped Topology

namespace CarmichaelPrimeFactors

/-- The number of Carmichael numbers $n \le x$ with exactly $R$ distinct prime factors. -/
noncomputable def carmichaelCount (R : ℕ) (x : ℝ) : ℕ :=
  {n : ℕ | IsCarmichael n ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ x}.ncard

/--
There are infinitely many Carmichael numbers with exactly three prime factors.
-/
@[category research open, AMS 11]
theorem infinite_carmichael_three_prime_factors :
    {n : ℕ | IsCarmichael n ∧ n.primeFactors.card = 3}.Infinite := by
  sorry

/--
For every $R \ge 3$ there are infinitely many Carmichael numbers with exactly $R$ prime factors.

The case of all sufficiently large $R$ is only known to give existence (Larsen--Wright), and
existence is known for $3 \le R \le 10^{10}$ by computation.
-/
@[category research open, AMS 11]
theorem infinite_carmichael_card_primeFactors (R : ℕ) (hR : 3 ≤ R) :
    {n : ℕ | IsCarmichael n ∧ n.primeFactors.card = R}.Infinite := by
  sorry

/--
For every $R \ge 3$ there is a Carmichael number with exactly $R$ prime factors.
-/
@[category research open, AMS 11]
theorem infinite_carmichael_card_primeFactors.variants.exists (R : ℕ) (hR : 3 ≤ R) :
    ∃ n : ℕ, IsCarmichael n ∧ n.primeFactors.card = R := by
  sorry

/--
**Chernick's form.** There are infinitely many $k$ such that $6k+1$, $12k+1$ and $18k+1$ are all
prime. This is a case of Dickson's conjecture. For such $k$ the product is a Carmichael number
with three prime factors, so it implies `infinite_carmichael_three_prime_factors`.
-/
@[category research open, AMS 11]
theorem infinite_carmichael_three_prime_factors.variants.chernick :
    {k : ℕ | (6 * k + 1).Prime ∧ (12 * k + 1).Prime ∧ (18 * k + 1).Prime}.Infinite := by
  sorry

/--
**Granville--Pomerance conjecture.** For every $R \ge 3$, the number of Carmichael numbers up to
$x$ with exactly $R$ prime factors is $x^{1/R + o(1)}$.
-/
@[category research open, AMS 11]
theorem granville_pomerance (R : ℕ) (hR : 3 ≤ R) :
    Tendsto (fun x : ℝ ↦ Real.log (carmichaelCount R x) / Real.log x) atTop (𝓝 (1 / R)) := by
  sorry

end CarmichaelPrimeFactors
