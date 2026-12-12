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
# Tao's Optimization Constant 44a / Relevant variables in bounded degree Boolean functions

*References:*
- [Tao's Optimization Constant 44a](https://teorth.github.io/optimizationproblems/constants/44a.html)
- [CHS2020] Chiarelli, J., Hatami, P. and Saks, M., *An asymptotically tight bound on the
  number of relevant variables in a bounded degree Boolean function*, Combinatorica 40
  (2020), 237--244. [arXiv:1801.08564](https://arxiv.org/abs/1801.08564)
- [Wel2022] Wellens, J., *Relationships between the number of inputs and other complexity
  measures of Boolean functions*, Discrete Analysis 2022:20.
  [arXiv:2005.00566](https://arxiv.org/abs/2005.00566)
-/

@[expose] public section

namespace Constant44

/-- The Möbius coefficient of the multilinear polynomial representing `f` at the monomial
`∏ i ∈ S, x_i`, namely `∑ T ⊆ S, (-1)^{|S \ T|} f(1_T)`. -/
noncomputable def moebiusCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    (if f (fun i => decide (i ∈ T)) then 1 else 0)

/-- The degree of `f`, i.e. the largest `|S|` with nonzero Möbius coefficient. The zero
function has degree `0`. -/
noncomputable def boolDegree {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (Fin n), S.card = k ∧ moebiusCoeff f S ≠ 0}

/-- A variable is relevant if flipping it changes the value of `f` for some input. -/
def relevant {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x

/-- The number of relevant variables of `f`. -/
noncomputable def relevantCount {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n => relevant f i)).card

/-- `R(d, n)`: the maximal number of relevant variables of a Boolean function on `n` variables
of degree at most `d`. -/
noncomputable def maxRelevant (d n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ f : (Fin n → Bool) → Bool, boolDegree f ≤ d ∧ k = relevantCount f}

/-- `R_d = sup_{n ≥ d} R(d, n)`. -/
noncomputable def R (d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ n : ℕ, d ≤ n ∧ k = maxRelevant d n}

/-- **Tao's Optimization Constant 44a**: the smallest constant `C` such that every Boolean
function `f` has at most `C · 2 ^ deg(f)` relevant variables,
$$C_{44} = \sup_{d \ge 1} \frac{R_d}{2^d}.$$ -/
@[optimization_constant "44a"]
noncomputable def C44 : ℝ :=
  sSup {r : ℝ | ∃ d : ℕ, 1 ≤ d ∧ r = (R d : ℝ) / (2 : ℝ) ^ d}

/-- The lower bound of Chiarelli, Hatami and Saks [CHS2020]: `R_d ≥ 3·2^(d-1) - 2`, hence
`C44 ≥ 3/2`. -/
@[category research solved, AMS 5]
theorem c44_lower_bound : (3 / 2 : ℝ) ≤ C44 := by
  sorry

/-- The upper bound of Wellens [Wel2022]: `C44 ≤ 4.394`. -/
@[category research solved, AMS 5]
theorem c44_upper_bound : C44 ≤ 4.394 := by
  sorry

def c44_eq.answer : ℝ := sorry

/-- What is the exact value of the constant `C44`? The known range is `3/2 ≤ C44 ≤ 4.394`. -/
@[category research open, question value, AMS 5]
theorem c44_eq : C44 = c44_eq.answer := by
  sorry

end Constant44
