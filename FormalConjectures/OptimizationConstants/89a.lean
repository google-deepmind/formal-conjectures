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
# Tao's Optimization Constant 89a / Ramsey multiplicity constant of `K₄`

*References:*
- [Tao's Optimization Constant 89a](https://teorth.github.io/optimizationproblems/constants/89a.html)
- [Erd1962] Erdős, P., *On the number of complete subgraphs contained in certain graphs*,
  Magyar Tud. Akad. Mat. Kutató Int. Közl. 7 (1962), 459--464.
- [Tho1989] Thomason, A., *A disproof of a conjecture of Erdős in Ramsey theory*,
  J. London Math. Soc. (2) 39 (1989), 246--255.
- [GLLV2022] Grzesik, A., Lee, J., Lidický, B. and Volec, J., *On tripartite common graphs*,
  Combin. Probab. Comput. 31 (2022), 907--923.
  [arXiv:2012.02057](https://arxiv.org/abs/2012.02057)
- [Sta2026] Staroselets, I., *Certified 7680-block continuous balanced sign-split step graphon
  for the Ramsey multiplicity of `K₄`*, 2026.
  [GitHub](https://github.com/sunil123456897/lean-dag-rsi/tree/477024cffe4b2e28c6b310e879e38617d969f3ef/c89_certificate_package)
-/

@[expose] public section

open Filter

namespace Constant89

/-- The number of 4-element vertex sets that are monochromatic in the 2-colouring of `K_n`
given by a graph `G` (red edges) and its complement (blue edges). -/
noncomputable def monoK4 (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter (fun S : Finset (Fin n) =>
    S.card = 4 ∧ (G.IsClique (S : Set (Fin n)) ∨ Gᶜ.IsClique (S : Set (Fin n))))).card

/-- The minimum density of monochromatic copies of `K₄` over all 2-colourings of `K_n`. -/
noncomputable def minMonoK4Density (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ G : SimpleGraph (Fin n), r = (monoK4 n G : ℝ) / (Nat.choose n 4 : ℝ)}

/-- **Tao's Optimization Constant 89a / Ramsey multiplicity constant of `K₄`**:
$$C_{89} = \lim_{n \to \infty} \frac{\min k_4}{\binom{n}{4}},$$
where the minimum is over all 2-colourings of the edges of `K_n`. The limit exists by an
averaging argument, so the displayed `limsup` is the value. -/
@[optimization_constant "89a"]
noncomputable def C89 : ℝ :=
  limsup minMonoK4Density atTop

/-- The lower bound `1/33.77 ≈ 0.0296` of Grzesik, Lee, Lidický and Volec [GLLV2022],
recorded as the truncation `0.0296`. -/
@[category research solved, AMS 5]
theorem c89_lower_bound : (0.0296 : ℝ) ≤ C89 := by
  sorry

/-- The upper bound `0.0301388757` of Staroselets [Sta2026]. -/
@[category research solved, AMS 5]
theorem c89_upper_bound : C89 ≤ 0.0301388757 := by
  sorry

def c89_eq.answer : ℝ := sorry

/-- What is the exact Ramsey multiplicity constant of `K₄`? Erdős conjectured `1/32`, which
was disproved by Thomason [Tho1989]; the exact value is unknown. -/
@[category research open, question value, AMS 5]
theorem c89_eq : C89 = c89_eq.answer := by
  sorry

end Constant89
