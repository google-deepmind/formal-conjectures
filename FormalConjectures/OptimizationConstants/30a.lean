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
# Tao's Optimization Constant 30a / Stanley--Wilf limit for the pattern 1324

Let `S_n(1324)` be the number of permutations of `{1, ..., n}` avoiding the pattern `1324`.
`C30a` is the growth constant `lim_n S_n(1324)^{1/n}`, which exists and is finite by
Marcus--Tardos and Arratia.

The known range is `9.81 ≤ C30a ≤ 13.5`.

*References:*
- [Tao's Optimization Constant 30a](https://teorth.github.io/optimizationproblems/constants/30a.html)
- [CJS12] Claesson, A., Jelínek, V., Steingrímsson, E., *Upper bounds for the Stanley--Wilf
  limit of 1324 and other layered patterns*, J. Combin. Theory Ser. A 119 (2012), 1680--1691.
- [BBEPP2017] Bevan, D., Brignall, R., Elvey Price, A., Pantone, J., *A stretchability
  theorem for grid classes*, 2017.
- [Bev] Bevan, D., *Growth rates of permutation grid classes, tours on graphs, and the
  spectral radius*, Trans. Amer. Math. Soc. 367 (2015), 5863--5889.
-/

@[expose] public section

open Filter

namespace Constant30a

/-- A permutation contains the pattern `1324` if some increasing quadruple of positions has
values in the relative order `1 < 3 < 2 < 4`. -/
def Contains1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ σ i < σ k ∧ σ k < σ j ∧ σ j < σ l

/-- `S_n(1324)`: the number of permutations of `Fin n` avoiding the pattern `1324`. -/
noncomputable def avCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => ¬ Contains1324 σ)).card

/-- **Tao's Optimization Constant 30a / Stanley--Wilf limit for `1324`**: the growth constant
`lim_n S_n(1324)^{1/n}`. -/
@[optimization_constant "30a"]
noncomputable def C30 : ℝ :=
  limUnder atTop (fun n : ℕ => (avCount n : ℝ) ^ (1 / (n : ℝ)))

/-- The lower bound `9.81` recorded by Bevan [Bev] (Table 1 of [BBEPP2017]). -/
@[category research solved, AMS 5]
theorem c30_lower_bound : (9.81 : ℝ) ≤ C30 := by
  sorry

/-- The upper bound `13.5` of Bevan, Brignall, Elvey Price and Pantone [BBEPP2017]. -/
@[category research solved, AMS 5]
theorem c30_upper_bound : C30 ≤ 13.5 := by
  sorry

def c30_eq.answer : ℝ := sorry

/-- What is the Stanley--Wilf limit for the pattern `1324`? The known range is
`9.81 ≤ C30a ≤ 13.5`. -/
@[category research open, question value, AMS 5]
theorem c30_eq : C30 = c30_eq.answer := by
  sorry

end Constant30a
