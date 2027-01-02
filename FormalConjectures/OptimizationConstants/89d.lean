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
# Tao's Optimization Constant 89d / Ramsey multiplicity constant of `K₇`

*References:*
- [Tao's Optimization Constant 89d](https://teorth.github.io/optimizationproblems/constants/89d.html)
- [Erd1962] Erdős, P., *On the number of complete subgraphs contained in certain graphs*,
  Magyar Tud. Akad. Mat. Kutató Int. Közl. 7 (1962), 459--464.
- [ES1935] Erdős, P. and Szekeres, G., *A combinatorial problem in geometry*,
  Compositio Math. 2 (1935), 463--470.
- [JST1996] Jagger, C., Šťovíček, P. and Thomason, A., *Multiplicities of subgraphs*,
  Combinatorica 16 (1996), 123--141.
- [DFL2012] Deza, M., Franek, F. and Liu, W., *On the structure of the body of states with
  optimal Ramsey multiplicity*, 2012.
-/

@[expose] public section

open Filter

namespace Constant89d

/-- The number of 7-element vertex sets that are monochromatic in the 2-colouring of `K_n`
given by a graph `G` (red edges) and its complement (blue edges). -/
noncomputable def monoK7 (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter (fun S : Finset (Fin n) =>
    S.card = 7 ∧ (G.IsClique (S : Set (Fin n)) ∨ Gᶜ.IsClique (S : Set (Fin n))))).card

/-- The minimum density of monochromatic copies of `K₇` over all 2-colourings of `K_n`. -/
noncomputable def minMonoK7Density (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ G : SimpleGraph (Fin n), r = (monoK7 n G : ℝ) / (Nat.choose n 7 : ℝ)}

/-- **Tao's Optimization Constant 89d / Ramsey multiplicity constant of `K₇`**:
$$C_{89d} = \lim_{n \to \infty} \frac{\min k_7}{\binom{n}{7}},$$
where the minimum is over all 2-colourings of the edges of `K_n`. The limit exists, so the
displayed `limsup` is the value. -/
@[optimization_constant "89d"]
noncomputable def C89d : ℝ :=
  limsup minMonoK7Density atTop

/-- The averaging lower bound `1/C(924,7)` of Erdős and Szekeres [ES1935]: since
`R(7,7) ≤ C(12,6) = 924`, every 2-colouring of a large complete graph has monochromatic
`K₇` density at least `1/C(924,7)`. -/
@[category research solved, AMS 5]
theorem c89d_lower_bound : 1 / (Nat.choose 924 7 : ℝ) ≤ C89d := by
  sorry

/-- The upper bound `2^{1-21} = 2^{-20}` of Erdős [Erd1962], attained by the uniformly random
colouring. -/
@[category research solved, AMS 5]
theorem c89d_upper_bound : C89d ≤ (2 : ℝ) ^ (-20 : ℤ) := by
  sorry

def c89d_eq.answer : ℝ := sorry

/-- What is the exact Ramsey multiplicity constant of `K₇`? Erdős conjectured `2^{-20}`, which
was disproved; the best published bound recorded on the constants site is
`0.6869 · 2^{-20}` [DFL2012]. -/
@[category research open, question value, AMS 5]
theorem c89d_eq : C89d = c89d_eq.answer := by
  sorry

end Constant89d
