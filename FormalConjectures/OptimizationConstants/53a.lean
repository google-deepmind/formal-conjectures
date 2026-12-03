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
# Tao's Optimization Constant 53a / Normalized Davenport constant of `C_n^3`

*References:*
- [Tao's Optimization Constant 53a](https://teorth.github.io/optimizationproblems/constants/53a.html)
- [GG2006] Gao, W. and Geroldinger, A., *Zero-sum problems in finite abelian groups:
  a survey*, Expo. Math. 24 (2006), 337--369.
  [DOI](https://doi.org/10.1016/j.exmath.2006.07.002)
- [Grinsztajn2026] Grinsztajn, M., *An upper bound for the Davenport constant of `C_n^3`*,
  2026. [PDF](https://github.com/maaxgrin/davenport-cn3-bound/blob/main/davenport_cn3_bound.pdf)
-/

@[expose] public section

open scoped BigOperators

namespace Constant53

/-- The **Davenport constant** `D(G)` of a finite abelian group `G`: the least `l` such that
every sequence `S : Fin l → G` has a nonempty zero-sum subsequence. -/
noncomputable def davenportConstant (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  sInf {l : ℕ | ∀ S : Fin l → G, ∃ I : Finset (Fin l), I.Nonempty ∧ ∑ i ∈ I, S i = 0}

/-- The normalized Davenport constant `(D(C_n^3) - 1) / (n - 1)` of the rank-three group
`C_n^3 = (ZMod n)^3`, for `n ≥ 2`. -/
noncomputable def normalizedDavenport (n : ℕ) (hn : 2 ≤ n) : ℝ :=
  letI : NeZero n := ⟨by omega⟩
  ((davenportConstant (Fin 3 → ZMod n) : ℝ) - 1) / ((n : ℝ) - 1)

/-- **Tao's Optimization Constant 53a / maximal normalized Davenport constant of `C_n^3`**:
$$C_{53} = \sup_{n \ge 2} \frac{D(C_n^3) - 1}{n - 1}.$$ -/
@[optimization_constant "53a"]
noncomputable def C53 : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n), r = normalizedDavenport n hn}

/-- The lower bound of Gao and Geroldinger [GG2006]: `D(C_n^3) ≥ 3(n-1)+1`, hence
`C53 ≥ 3`. -/
@[category research solved, AMS 11]
theorem c53_lower_bound : (3 : ℝ) ≤ C53 := by
  sorry

/-- The upper bound of Grinsztajn [Grinsztajn2026]: `D(C_n^3) ≤ 4n - P(n) - 2 ≤ 4(n-1)`,
where `P(n)` is the largest primary component of `n`, hence `C53 ≤ 4`. -/
@[category research solved, AMS 11]
theorem c53_upper_bound : C53 ≤ 4 := by
  sorry

def c53_eq.answer : ℝ := sorry

/-- What is the exact value of `C53`? It is conjectured, in the stronger pointwise form
`D(C_n^3) = 3(n-1)+1`, that `C53 = 3`; the known range is `3 ≤ C53 ≤ 4`. -/
@[category research open, question value, AMS 11]
theorem c53_eq : C53 = c53_eq.answer := by
  sorry

end Constant53
