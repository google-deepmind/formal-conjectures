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
# Mathoverflow 518076: A Bombieri–Vinogradov theorem for primes of the form $x^2+y^4$

Let $\Lambda$ be the von Mangoldt function and $\varphi$ Euler's totient function. Define
$$\psi_{2,4}(X;q,a)=\sum_{\substack{x,y\ge 1\\ x^2+y^4\le X\\ x^2+y^4\equiv a\pmod q}}
\Lambda(x^2+y^4),\qquad \kappa=\int_0^1(1-t^4)^{1/2}\,dt.$$
The question asks whether these weighted representations have a positive level of distribution
over moduli $q$ whose prime divisors are all congruent to $3$ modulo $4$.

*References:*
- [mathoverflow/518076](https://mathoverflow.net/questions/518076).
- Asked by [*tianyi_ye*](https://mathoverflow.net/users/600188/tianyi-ye).
-/

@[expose] public section

namespace Mathoverflow518076

/-- The constant $\kappa=\int_0^1(1-t^4)^{1/2}\,dt$. -/
noncomputable def kappa : ℝ := ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 4)

/-- The von Mangoldt sum over positive integers $x,y$ with $x^2+y^4\le X$ and
$x^2+y^4\equiv a\pmod q$. -/
noncomputable def psi (X : ℝ) (q a : ℕ) : ℝ :=
  ∑ v ∈ ((Finset.Icc 1 ⌊X⌋₊) ×ˢ (Finset.Icc 1 ⌊X⌋₊)).filter
      (fun v : ℕ × ℕ => ((v.1 ^ 2 + v.2 ^ 4 : ℕ) : ℝ) ≤ X ∧
        v.1 ^ 2 + v.2 ^ 4 ≡ a [MOD q]),
    ArithmeticFunction.vonMangoldt (v.1 ^ 2 + v.2 ^ 4)

/-- The maximum discrepancy from the expected main term over reduced residue classes modulo
$q$. -/
noncomputable def discrepancy (X : ℝ) (q : ℕ) : ℝ :=
  sSup ((fun a : ℕ => |psi X q a -
    4 * kappa / Real.pi * X ^ (3 / 4 : ℝ) / (q.totient : ℝ)|) ''
      {a : ℕ | a < q ∧ Nat.Coprime a q})

/-- Does there exist a fixed $\theta>0$ such that for every $A>0$ there is $B>0$ for which,
with $Q=X^\theta(\log X)^{-B}$, the sum of the maximal discrepancies over $1\le q\le Q$
whose prime factors are all $3$ modulo $4$ is $O_A(X^{3/4}/(\log X)^A)$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_518076 :
    ∃ θ : ℝ, 0 < θ ∧ ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧
      ∃ C X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
        (∑ q ∈ (Finset.Icc 1 ⌊X ^ θ * (Real.log X) ^ (-B)⌋₊).filter
            (fun q => ∀ p ∈ q.primeFactors, p % 4 = 3),
          discrepancy X q) ≤
        C * X ^ (3 / 4 : ℝ) / (Real.log X) ^ A := by
  sorry

end Mathoverflow518076
