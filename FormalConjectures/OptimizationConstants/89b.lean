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
# Tao's Optimization Constant 89b / Ramsey multiplicity constant of `K₅`

*References:*
- [Tao's Optimization Constant 89b](https://teorth.github.io/optimizationproblems/constants/89b.html)
- [Erd1962] Erdős, P., *On the number of complete subgraphs contained in certain graphs*,
  Magyar Tud. Akad. Mat. Kutató Int. Közl. 7 (1962), 459--464.
- [Tho1989] Thomason, A., *A disproof of a conjecture of Erdős in Ramsey theory*,
  J. London Math. Soc. (2) 39 (1989), 246--255.
- [PPSS2024] Potechin, A., Palmer, C., Singh, M. and Sotiris, A., *Flag algebra lower bounds
  and improved upper bounds for Ramsey multiplicities*, 2024.
-/

@[expose] public section

open Filter

namespace Constant89b

/-- The number of 5-element vertex sets that are monochromatic in the 2-colouring of `K_n`
given by a graph `G` (red edges) and its complement (blue edges). -/
noncomputable def monoK5 (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter (fun S : Finset (Fin n) =>
    S.card = 5 ∧ (G.IsClique (S : Set (Fin n)) ∨ Gᶜ.IsClique (S : Set (Fin n))))).card

/-- The minimum density of monochromatic copies of `K₅` over all 2-colourings of `K_n`. -/
noncomputable def minMonoK5Density (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ G : SimpleGraph (Fin n), r = (monoK5 n G : ℝ) / (Nat.choose n 5 : ℝ)}

/-- **Tao's Optimization Constant 89b / Ramsey multiplicity constant of `K₅`**:
$$C_{89b} = \lim_{n \to \infty} \frac{\min k_5}{\binom{n}{5}},$$
where the minimum is over all 2-colourings of the edges of `K_n`. The limit exists, so the
displayed `limsup` is the value. -/
@[optimization_constant "89b"]
noncomputable def C89b : ℝ :=
  limsup minMonoK5Density atTop

/-- The lower bound `0.001524` of Potechin, Palmer, Singh and Sotiris [PPSS2024]. -/
@[category research solved, AMS 5]
theorem c89b_lower_bound : (0.001524 : ℝ) ≤ C89b := by
  sorry

/-- The upper bound `2^{1-10} = 1/512` of Erdős [Erd1962], attained by the uniformly random
colouring. -/
@[category research solved, AMS 5]
theorem c89b_upper_bound : C89b ≤ (2 : ℝ) ^ (-9 : ℤ) := by
  sorry

def c89b_eq.answer : ℝ := sorry

/-- What is the exact Ramsey multiplicity constant of `K₅`? Erdős conjectured `1/512`, which
was disproved by Thomason [Tho1989]; the known range is `0.001524 ≤ C89b < 1/512`. -/
@[category research open, question value, AMS 5]
theorem c89b_eq : C89b = c89b_eq.answer := by
  sorry

end Constant89b
