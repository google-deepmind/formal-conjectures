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
# Tao's Optimization Constant 89c / Ramsey multiplicity constant of `K₆`

*References:*
- [Tao's Optimization Constant 89c](https://teorth.github.io/optimizationproblems/constants/89c.html)
- [Erd1962] Erdős, P., *On the number of complete subgraphs contained in certain graphs*,
  Magyar Tud. Akad. Mat. Kutató Int. Közl. 7 (1962), 459--464.
- [ES1935] Erdős, P. and Szekeres, G., *A combinatorial problem in geometry*,
  Compositio Math. 2 (1935), 463--470.
- [Fra2002] Franek, F., *On the Ramsey multiplicity of `K_6`*, Ars Combin. 64 (2002),
  437--453.
- [Jac2026] Jacob, *Certified step graphon for the Ramsey multiplicity of `K_6`*, 2026.
-/

@[expose] public section

open Filter

namespace Constant89c

/-- The number of 6-element vertex sets that are monochromatic in the 2-colouring of `K_n`
given by a graph `G` (red edges) and its complement (blue edges). -/
noncomputable def monoK6 (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter (fun S : Finset (Fin n) =>
    S.card = 6 ∧ (G.IsClique (S : Set (Fin n)) ∨ Gᶜ.IsClique (S : Set (Fin n))))).card

/-- The minimum density of monochromatic copies of `K₆` over all 2-colourings of `K_n`. -/
noncomputable def minMonoK6Density (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ G : SimpleGraph (Fin n), r = (monoK6 n G : ℝ) / (Nat.choose n 6 : ℝ)}

/-- **Tao's Optimization Constant 89c / Ramsey multiplicity constant of `K₆`**:
$$C_{89c} = \lim_{n \to \infty} \frac{\min k_6}{\binom{n}{6}},$$
where the minimum is over all 2-colourings of the edges of `K_n`. The limit exists, so the
displayed `limsup` is the value. -/
@[optimization_constant "89c"]
noncomputable def C89c : ℝ :=
  limsup minMonoK6Density atTop

/-- The averaging lower bound `1/C(252,6)` of Erdős and Szekeres [ES1935]: since
`R(6,6) ≤ C(10,5) = 252`, every 2-colouring of a large complete graph has monochromatic
`K₆` density at least `1/C(252,6)`. -/
@[category research solved, AMS 5]
theorem c89c_lower_bound : 1 / (Nat.choose 252 6 : ℝ) ≤ C89c := by
  sorry

/-- The upper bound `2^{1-15} = 2^{-14}` of Erdős [Erd1962], attained by the uniformly random
colouring. -/
@[category research solved, AMS 5]
theorem c89c_upper_bound : C89c ≤ (2 : ℝ) ^ (-14 : ℤ) := by
  sorry

def c89c_eq.answer : ℝ := sorry

/-- What is the exact Ramsey multiplicity constant of `K₆`? Erdős conjectured `2^{-14}`, which
was disproved for all `K_t` with `t ≥ 4`; the best published upper bound is
`0.7406983191 · 2^{-14}`. -/
@[category research open, question value, AMS 5]
theorem c89c_eq : C89c = c89c_eq.answer := by
  sorry

end Constant89c
