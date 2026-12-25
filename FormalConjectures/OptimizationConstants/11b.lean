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
# Tao's Optimization Constant 11b / critical exponent on the Hamming cube

For the Hamming cube `Q_n = {0,1}^n` and a half-size set `A ⊆ Q_n`, let `h_A(x)` be the
number of neighbours of `x` in the complement of `A` if `x ∈ A`, and `0` otherwise.

`C11b` is the infimum of the exponents `β > 0` such that
`E[h_A(x)^β] ≥ 1/2` for every `n` and every half-size `A`.

It was recently proved that the critical exponent is exactly `1/2`.

*References:*
- [Tao's Optimization Constant 11b](https://teorth.github.io/optimizationproblems/constants/11b.html)
- [Har1966] Harper, L., *Optimal numberings and isoperimetric problems on graphs*,
  J. Comb. Theory 1 (1966), 385--393.
- [BIM2023] Beltran, D., Ivanisvili, P., Madrid, J., *On sharp isoperimetric inequalities on
  the hypercube*, arXiv:2303.06738 (2023).
- [DIR2024] Durcik, P., Ivanisvili, P., Roos, J., *Sharp isoperimetric inequalities on the
  Hamming cube near the critical exponent*, arXiv:2407.12674 (2024).
- [DIRX2026] Durcik, P., Ivanisvili, P., Roos, J., Xie, X., *Sharp isoperimetric inequalities
  on the Hamming cube II: The critical exponent*, arXiv:2602.20462 (2026).
-/

@[expose] public section

namespace Constant11b

/-- `h_A(x)`: for `x ∈ A`, the number of Hamming neighbours of `x` lying outside `A`;
otherwise `0`. -/
noncomputable def hA {n : ℕ} (A : Finset (Fin n → Bool)) (x : Fin n → Bool) : ℕ := by
  classical
  exact if x ∈ A then
    (Finset.univ.filter (fun y : Fin n → Bool => hammingDist x y = 1 ∧ y ∉ A)).card
  else 0

/-- The expectation of `h_A^β` for a uniformly random vertex of the cube. -/
noncomputable def meanMoment {n : ℕ} (A : Finset (Fin n → Bool)) (β : ℝ) : ℝ :=
  (∑ x : Fin n → Bool, (hA A x : ℝ) ^ β) / (Fintype.card (Fin n → Bool) : ℝ)

/-- **Tao's Optimization Constant 11b**: the infimum of the exponents `β > 0` for which
`E[h_A^β] ≥ 1/2` holds for every half-size subset of every Hamming cube. -/
@[optimization_constant "11b"]
noncomputable def C11b : ℝ :=
  sInf {β : ℝ | 0 < β ∧ ∀ (n : ℕ) (A : Finset (Fin (n + 1) → Bool)),
    A.card = 2 ^ n → (1 / 2 : ℝ) ≤ meanMoment A β}

/-- The lower bound `1/2` of [BIM2023]: for every `β < 1/2`, Hamming balls give half-size
sets with `E[h_A^β]` arbitrarily small as the dimension grows. -/
@[category research solved, AMS 5]
theorem c11b_lower_bound : 1 / 2 ≤ C11b := by
  sorry

/-- The upper bound `1/2` of [DIRX2026]: the exponent `β = 1/2` already satisfies the
inequality for all half-size sets. -/
@[category research solved, AMS 5]
theorem c11b_upper_bound : C11b ≤ 1 / 2 := by
  sorry

/-- The critical exponent on the Hamming cube is exactly `1/2` [BIM2023], [DIRX2026]. -/
@[category research solved, AMS 5]
theorem c11b_eq : C11b = 1 / 2 := le_antisymm c11b_upper_bound c11b_lower_bound

end Constant11b
