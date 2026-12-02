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
# Tao's Optimization Constant 81a / Brun's constant

*References:*
- [Tao's Optimization Constant 81a](https://teorth.github.io/optimizationproblems/constants/81a.html)
- [PT2018] Platt, D. and Trudgian, T., *From Analysis to Visualization*, 2020.
- [Rex2026] GitHub proof note by rexmhall09, 2026.
- [D2025] Dunn, *Bulletin of the Australian Mathematical Society*, 2025.
-/

@[expose] public section

open Set

namespace Constant81

/-- The contribution `1 / p + 1 / (p + 2)` of the twin-prime pair with lesser member `p`. -/
private noncomputable def twinTerm (p : ℕ) : ℝ :=
  (p : ℝ)⁻¹ + ((p + 2 : ℕ) : ℝ)⁻¹

/-- **Tao's Optimization Constant 81a / Brun's constant**: the sum of the reciprocals of the
twin primes,
$$\sum_{\substack{p \text{ prime} \\ p + 2 \text{ prime}}}
  \left(\frac{1}{p} + \frac{1}{p + 2}\right).$$
The series converges by Brun's theorem. -/
@[optimization_constant "81a"]
noncomputable def C81a : ℝ :=
  ∑' (p : {n : ℕ // Nat.Prime n ∧ Nat.Prime (n + 2)}), twinTerm p

/-- The lower bound of Platt and Trudgian [PT2018]. -/
@[category research solved, AMS 11]
theorem c81a_lower_bound : 1.840503 < C81a := by
  sorry

/-- The unconditional upper bound of [Rex2026]. Conditional on GRH, Dunn [D2025] proves the
stronger upper bound `2.1594`. -/
@[category research solved, AMS 11]
theorem c81a_upper_bound : C81a < 2.28105 := by
  sorry

def mem_Ico_c81a.answer : ℝ := sorry

/-- How can the best known upper bound `2.28105` be improved? -/
@[category research open, question value, AMS 11]
theorem mem_Ico_c81a : mem_Ico_c81a.answer ∈ Ico C81a 2.28105 := by
  sorry

def mem_Ioc_c81a.answer : ℝ := sorry

/-- How can the best known lower bound `1.840503` be improved? -/
@[category research open, question value, AMS 11]
theorem mem_Ioc_c81a : mem_Ioc_c81a.answer ∈ Ioc 1.840503 C81a := by
  sorry

def c81a_eq.answer : ℝ := sorry

/-- What is the exact value of Brun's constant? -/
@[category research open, question value, AMS 11]
theorem c81a_eq : C81a = c81a_eq.answer := by
  sorry

end Constant81
