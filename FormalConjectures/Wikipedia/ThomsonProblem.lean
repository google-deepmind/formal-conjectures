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
# The Thomson problem

The *Thomson problem*, posed by J. J. Thomson in 1904, asks for the configuration of $n$ electrons
on the unit sphere that minimizes the electrostatic Coulomb energy
$$U = \sum_{i < j} \frac{1}{r_{ij}},$$
where $r_{ij}$ is the distance between electrons $i$ and $j$.

The minimum is known exactly only for a handful of values of $n$: the trivial case $n = 1$ (energy
$0$), $n = 2$ (antipodal points), $n = 3$ (equilateral triangle on a great circle), $n = 4$
(regular tetrahedron), $n = 5$ (triangular bipyramid), $n = 6$ (regular octahedron), $n = 8$
(square antiprism) and $n = 12$ (regular icosahedron).

*References:*
- [Wikipedia: Thomson problem](https://en.wikipedia.org/wiki/Thomson_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- J. J. Thomson, *On the structure of the atom*, Philosophical Magazine 7 (1904), 237–265.
- T. Erber and G. M. Hockney, *Equilibrium configurations of $N$ equal charges on a sphere*,
  Journal of Physics A 24 (1991), L1369–L1377.
-/

@[expose] public section

open scoped EuclideanGeometry

namespace ThomsonProblem

/-- The Coulomb energy $\sum_{p < q} 1 / \operatorname{dist}(p, q)$ of a finite set of points,
written as half the sum over ordered pairs of distinct points. -/
noncomputable def coulombEnergy (P : Finset ℝ³) : ℝ :=
  (∑ p ∈ P, ∑ q ∈ P.erase p, 1 / dist p q) / 2

/-- The minimal Coulomb energy of `n` points on the unit sphere in $\mathbb{R}^3$. -/
noncomputable def thomsonEnergy (n : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ P : Finset ℝ³, P.card = n ∧ (∀ p ∈ P, ‖p‖ = 1) ∧ e = coulombEnergy P}

/-- The answer to the Thomson problem. -/
def thomson_problem.answer : ℕ → ℝ := sorry

/--
**The Thomson problem.** What is the minimum electrostatic energy of $n$ electrons constrained to
the unit sphere, where the energy is the sum of $1 / r_{ij}$ over all pairs?
-/
@[category research open, question value, AMS 52]
theorem thomson_problem (n : ℕ) (hn : 1 ≤ n) :
    thomsonEnergy n = thomson_problem.answer n := by
  sorry

/-- The answer to the configuration form of the Thomson problem. -/
def thomson_configuration.answer : ℕ → Finset ℝ³ := sorry

/--
**The Thomson problem (minimizing configuration).** For each $n \geq 1$, give a configuration of
$n$ points on the unit sphere whose Coulomb energy is minimal.
-/
@[category research open, AMS 52]
theorem thomson_configuration (n : ℕ) (hn : 1 ≤ n) :
    (thomson_configuration.answer n).card = n ∧
      (∀ p ∈ thomson_configuration.answer n, ‖p‖ = 1) ∧
      coulombEnergy (thomson_configuration.answer n) = thomsonEnergy n := by
  sorry

/-- For $n = 2$, the minimal Coulomb energy is $1/2$, attained by antipodal points.
See [Wikipedia, Known exact solutions](https://en.wikipedia.org/wiki/Thomson_problem#Known_exact_solutions). -/
@[category research solved, AMS 52]
theorem thomsonEnergy_two : thomsonEnergy 2 = 1 / 2 := by
  sorry

/-- For $n = 3$, the minimal Coulomb energy is $\sqrt{3}$, attained by an equilateral triangle on a
great circle.
See [Wikipedia, Known exact solutions](https://en.wikipedia.org/wiki/Thomson_problem#Known_exact_solutions). -/
@[category research solved, AMS 52]
theorem thomsonEnergy_three : thomsonEnergy 3 = Real.sqrt 3 := by
  sorry

/-- Every configuration has nonnegative Coulomb energy. -/
@[category API, AMS 52]
theorem coulombEnergy_nonneg (P : Finset ℝ³) : 0 ≤ coulombEnergy P := by
  unfold coulombEnergy
  positivity

/-- A single point has Coulomb energy $0$, so the minimal energy of one point is $0$. -/
@[category test, AMS 52]
theorem thomsonEnergy_one : thomsonEnergy 1 = 0 := by
  let p₀ : ℝ³ := !₂[1, 0, 0]
  have hp₀ : ‖p₀‖ = 1 := by
    have h2 : ‖p₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [p₀, Fin.sum_univ_three]
    nlinarith [norm_nonneg p₀]
  have hmem : (0 : ℝ) ∈ {e : ℝ | ∃ P : Finset ℝ³, P.card = 1 ∧ (∀ p ∈ P, ‖p‖ = 1) ∧
      e = coulombEnergy P} :=
    ⟨{p₀}, Finset.card_singleton p₀, by simpa using hp₀, by simp [coulombEnergy]⟩
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro e ⟨P, -, -, rfl⟩; exact coulombEnergy_nonneg P⟩ hmem
  · exact le_csInf ⟨0, hmem⟩ (by rintro e ⟨P, -, -, rfl⟩; exact coulombEnergy_nonneg P)

end ThomsonProblem
