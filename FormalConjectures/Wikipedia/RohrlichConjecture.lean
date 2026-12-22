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
# Rohrlich's Conjecture on Products of Gamma Values

*References:*
* [Ro78] D. Rohrlich, appendix to B. H. Gross, *On the periods of abelian integrals and a formula
  of Chowla and Selberg*, Invent. Math. **45** (1978), 193–211.
* [La78] S. Lang, *Relations de distributions et exemples classiques*, Séminaire
  Delange–Pisot–Poitou **19** (1977/78), no. 40.
* [Vi05] R. Vidūnas, *Expressions for values of the gamma function*, Kyushu J. Math. **59** (2005),
  267–283.

The functional equations of the Gamma function (the translation formula $\Gamma(x + 1) = x \Gamma(x)$,
the reflection formula $\Gamma(x) \Gamma(1 - x) = \pi / \sin(\pi x)$ and the Gauss multiplication
formula) produce many algebraic relations among the values $\Gamma(a)$ at rational arguments $a$.
Rohrlich's conjecture predicts that these account for all multiplicative relations: a product
$\Gamma(a_1) \cdots \Gamma(a_r)$ of Gamma values at rational points (not poles) is an algebraic
multiple of $\pi^{r/2}$ exactly when the fractional-part criterion below, coming from the
functional equations, holds.

Explicitly, if $D$ is a common denominator of $a_1, \dots, a_r$, the product is an algebraic
multiple of $\pi^{r/2}$ if and only if
$$\sum_{i=1}^{r} \{m a_i\} = \frac{r}{2} \qquad \text{for all } 1 \le m \le D - 1
\text{ with } \gcd(m, D) = 1,$$
where $\{x\}$ is the fractional part of $x$. The "if" direction follows from the functional
equations; the "only if" direction is open. The stronger Lang–Rohrlich conjecture describes all
polynomial relations among these values.

We state the conjecture for arguments that are not integers: if every $a_i$ is a positive integer,
then $D = 1$, the criterion is vacuous, but $\prod_i \Gamma(a_i)$ is a positive integer, which is
not an algebraic multiple of $\pi^{r/2}$ for $r \ge 1$.
-/

@[expose] public section

namespace RohrlichConjecture

open scoped BigOperators

/-- The product $\Gamma(a_1) \cdots \Gamma(a_r)$ of the values of the real Gamma function at the
rational numbers $a_1, \dots, a_r$. -/
noncomputable def gammaProd {r : ℕ} (a : Fin r → ℚ) : ℝ :=
  ∏ i, Real.Gamma (a i : ℝ)

/-- A real number $x$ is an **algebraic multiple** of $y$ if $x = \alpha y$ for some algebraic
real number $\alpha$. -/
def IsAlgebraicMultiple (x y : ℝ) : Prop :=
  ∃ α : ℝ, IsAlgebraic ℚ α ∧ x = α * y

/-- The common denominator $D = \operatorname{lcm}_i \operatorname{den}(a_i)$ of a finite family
of rational numbers. -/
def commonDenom {r : ℕ} (a : Fin r → ℚ) : ℕ :=
  Finset.univ.lcm fun i => (a i).den

/-- **Rohrlich's fractional-part criterion**: for every $1 \le m \le D - 1$ coprime to the common
denominator $D$, $\sum_i \{m a_i\} = r / 2$. -/
def FractionalPartCriterion {r : ℕ} (a : Fin r → ℚ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < commonDenom a → m.Coprime (commonDenom a) →
    ∑ i, Int.fract ((m : ℚ) * a i) = (r : ℚ) / 2

/-- The denominator of each argument divides the common denominator. -/
@[category API, AMS 11]
theorem den_dvd_commonDenom {r : ℕ} (a : Fin r → ℚ) (i : Fin r) :
    (a i).den ∣ commonDenom a :=
  Finset.dvd_lcm (Finset.mem_univ i)

/-- The product of Gamma values over a single argument is that value. -/
@[category API, AMS 11]
theorem gammaProd_one (a : Fin 1 → ℚ) : gammaProd a = Real.Gamma (a 0 : ℝ) := by
  simp [gammaProd]

/-- Every rational number is an algebraic multiple of $1$. -/
@[category test, AMS 11]
theorem isAlgebraicMultiple_rat (q : ℚ) : IsAlgebraicMultiple (q : ℝ) 1 :=
  ⟨q, isAlgebraic_ratCast ℚ q, by simp⟩

/-- $\Gamma(1/2) = \sqrt{\pi}$ is an algebraic multiple of $\pi^{1/2}$. -/
@[category test, AMS 11]
theorem gamma_one_half_isAlgebraicMultiple :
    IsAlgebraicMultiple (Real.Gamma (1 / 2)) (Real.pi ^ ((1 : ℝ) / 2)) := by
  refine ⟨1, isAlgebraic_one, ?_⟩
  rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, one_mul]

/-- $\Gamma(1/3)\Gamma(2/3) = 2\pi / \sqrt{3}$ is an algebraic multiple of $\pi$. -/
@[category test, AMS 11]
theorem gamma_one_third_mul_gamma_two_thirds :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 / Real.sqrt 3 * Real.pi := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
  rw [h, show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp

/-- The reflection pair $(1/3, 2/3)$ satisfies Rohrlich's fractional-part criterion. -/
@[category test, AMS 11]
theorem fractionalPartCriterion_one_third_two_thirds :
    FractionalPartCriterion ![(1 / 3 : ℚ), 2 / 3] := by
  have h1 : ((1 / 3 : ℚ)).den = 3 := by norm_num
  have h2 : ((2 / 3 : ℚ)).den = 3 := by norm_num
  have hden : commonDenom ![(1 / 3 : ℚ), 2 / 3] = 3 := by
    simp [commonDenom, Fin.univ_succ, h2]
  intro m hm1 hm2 hcop
  rw [hden] at hm2 hcop
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl
  · rw [Fin.sum_univ_two]; norm_num
  · rw [Fin.sum_univ_two]; norm_num

/--
**Rohrlich's Conjecture** ([Ro78], [La78]; explicit form as quoted in [Vi05]).

Let $a_1, \dots, a_r$ be rational numbers that are not integers, and let $D$ be their common
denominator. Then the product $\Gamma(a_1) \cdots \Gamma(a_r)$ is an algebraic multiple of
$\pi^{r/2}$ if and only if for all $m \in \{1, 2, \dots, D - 1\}$ coprime to $D$,
$\sum_i \{m a_i\} = r/2$.
-/
@[category research open, AMS 11 33]
theorem rohrlich_conjecture {r : ℕ} (hr : 0 < r) (a : Fin r → ℚ)
    (hnonint : ∀ i, ∀ n : ℤ, a i ≠ n) :
    IsAlgebraicMultiple (gammaProd a) (Real.pi ^ ((r : ℝ) / 2)) ↔
      FractionalPartCriterion a := by
  sorry

end RohrlichConjecture
