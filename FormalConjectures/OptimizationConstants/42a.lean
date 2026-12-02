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
# Tao's Optimization Constant 42a / Turán's pure power sum constant

*References:*
- [Tao's Optimization Constant 42a](https://teorth.github.io/optimizationproblems/constants/42a.html)
- [At61] Atkinson, F. V., *On sums of powers of complex numbers*, Acta Math. Acad. Sci. Hungar.
  (1961), 185–188.
- [Bir00] Biró, A., *An upper estimate in Turán's pure power sum problem*, Indag. Math. (N.S.)
  (2000), 499–508.
- [Vat26] Vatopoulos, N., *C42 ≤ 0.686360751…*, 2026.
- [C42rev26] Huang, J., *An explicit uniform lower bound for Turán's pure power sum constant*,
  2026. [DOI](https://doi.org/10.5281/zenodo.24502737)
-/

@[expose] public section

open Filter Set
open scoped BigOperators

namespace Constant42

/-- The extremal quantity `R n`: the minimum, over `n + 1` complex numbers of maximum modulus
one, of the largest modulus of the first `n + 1` power sums. The index is shifted by one to
avoid the empty tuple; this does not change the limit superior below. -/
noncomputable def R (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ z : Fin (n + 1) → ℂ,
    (∀ i, ‖z i‖ ≤ 1) ∧ (∃ i, ‖z i‖ = 1) ∧
    r = sSup (Set.range fun k : Fin (n + 1) =>
      ‖∑ i : Fin (n + 1), z i ^ (k.1 + 1)‖)}

/-- **Tao's Optimization Constant 42a / Turán's pure power sum constant**:
$$C_{42} = \limsup_{n \to \infty} R_n, \qquad
R_n = \min_{\substack{z_1, \ldots, z_n \in \mathbb{C} \\ \max_i |z_i| = 1}}
  \max_{1 \le k \le n} \left\lvert \sum_{i=1}^n z_i^k \right\rvert.$$ -/
@[optimization_constant "42a"]
noncomputable def C42 : ℝ :=
  limsup (fun n : ℕ => R n) atTop

/-- The lower bound of Huang [C42rev26]. -/
@[category research solved, AMS 30]
theorem c42_lower_bound : 0.501 ≤ C42 := by
  sorry

/-- The upper bound of Huang [C42rev26, Theorem 4]; the earlier bound `0.686360751` of
Vatopoulos [Vat26] is weaker. -/
@[category research solved, AMS 30]
theorem c42_upper_bound : C42 ≤ 0.6863607438 := by
  sorry

def mem_Ioc_c42.answer : ℝ := sorry

/-- How can the best known lower bound `0.501` be improved? -/
@[category research open, question value, AMS 30]
theorem mem_Ioc_c42 : mem_Ioc_c42.answer ∈ Ioc 0.501 C42 := by
  sorry

def mem_Ico_c42.answer : ℝ := sorry

/-- How can the best known upper bound `0.6863607438` be improved? -/
@[category research open, question value, AMS 30]
theorem mem_Ico_c42 : mem_Ico_c42.answer ∈ Ico C42 0.6863607438 := by
  sorry

def c42_eq.answer : ℝ := sorry

/-- What is the exact value of Turán's pure power sum constant? -/
@[category research open, question value, AMS 30]
theorem c42_eq : C42 = c42_eq.answer := by
  sorry

end Constant42
