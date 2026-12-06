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
# De Giorgi's conjecture

This file states a conjecture of De Giorgi about entire solutions to $Δ u + u - u^3 = 0$.
The conjecture is a rigidity theorem: in spatial dimension $n ≤ 8$, the level sets of bounded solutions
which satisfy $∂₁u > 0$ everywhere are hyperplanes. It has been shown that the condition $n ≤ 8$ is sharp.

The main theorems are:
- `DeGiorgi_le_eight`: the conjecture holds in dimension $n ≤ 8$.
- `DeGiorgi_ge_nine`: the conclusion of the conjecture does not hold if $n ≥ 9$.

The cases $1 ≤ n ≤ 8$ are also listed individually to enable partial solutions.
All cases $1 ≤ n ≤ 8$ are solved.

## Existing results
- The case $n = 1$ trivially holds ($u$ is injective since $∂_1 u > 0$).
- The case $n = 2$ was proven by Ghoussoub and Gui.
- The case $n = 3$ was proven by Ambrosio and Cabré.
- The case $n = 4$ was proven independently by Liu, Luo, Wang, Wei, Wei, and Wu, and by Chan,
  Fernández-Real, Figalli, Florit-Simon, and Serra.
- The case $4 ≤ n ≤ 8$ was proven under an extra assumption by Savin.
- The case $n = 8$ was proven by OpenAI. The cases $4 ≤ n ≤ 7$ follow, since a solution on $ℝ^n$
  extends to $ℝ^8$ by making it constant in the extra variables.
- The counterexample for $n ≥ 9$ was proven by Del Pino, Kowalczyk, and Wei.

## References
* [Ghoussoub, Gui](https://doi.org/10.1007/s002080050196),
  Mathematische Annalen 311 (1998) proves the conjecture for $n = 2$.
* [Ambrosio, Cabré](https://doi.org/10.1090/S0894-0347-00-00345-3),
  Journal of the American Mathematical Society 13 (2000) proves the conjecture for $n = 3$.
* Y. Liu, T. Luo, K. Wang, J. Wei, Y. Wei, and K. Wu, *Stable De Giorgi conjecture of the
  Allen–Cahn equation in $ℝ^3$*, [arXiv:2609.21680](https://arxiv.org/abs/2609.21680) (2026),
  Theorem 1.2, proves the conjecture for $n = 4$.
* H. Chan, X. Fernández-Real, A. Figalli, E. Florit-Simon, and J. Serra, *Stable solutions of the
  Allen–Cahn equation in dimension three are one-dimensional*,
  [arXiv:2609.30194](https://arxiv.org/abs/2609.30194) (2026), Corollary 1.2, proves the
  conjecture for $n = 4$.
* [Savin](https://doi.org/10.4007/annals.2009.169.41),
  Annals of Mathematics 169 (2009) proves the case $4 ≤ n ≤ 8$ under an additional assumption.
* OpenAI, *A positive resolution of De Giorgi's conjecture in dimension eight*,
  [PDF](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/De-Giorgis-conjecture-in-dimension-eight-September-26-2026/article.pdf)
  (2026), Theorem 1.1, proves the conjecture for $n = 8$.
* [Del Pino, Kowalczyk, Wei](http://dx.doi.org/10.4007/annals.2011.174.3.3),
  Annals of Mathematics 174 (2011) shows that the condition $n ≤ 8$ is sharp.
-/

@[expose] public section

open ContDiff Set InnerProductSpace MeasureTheory EuclideanGeometry
open scoped Laplacian

namespace DeGiorgi

variable {n : ℕ} [NeZero n]

/--
The function $u : ℝ^n → ℝ$ is a bounded classical solution to $Δ u + u - u^3 = 0$.
-/
structure IsBoundedSolution (u : ℝ^n → ℝ) : Prop where
  regular : ContDiff ℝ 2 u
  bounded : ∃ C, ∀ x, |u x| ≤ C
  solution : ∀ x, (Δ u x) + u x - (u x) ^ 3 = 0

/--
The first partial derivative of $u : ℝ^n → ℝ$ is strictly positive.
-/
def HasPositiveDeriv (u : ℝ^n → ℝ) : Prop :=
  ∀ x, 0 < lineDeriv ℝ u x (EuclideanSpace.single 0 1)

/--
The level sets of $u : ℝ^n → ℝ$ are hyperplanes. This is expressed by stating that there exists
some affine subspace with rank $n - 1$ which coincides with the level set.
-/
def HasHyperplaneLevelSets (u : ℝ^n → ℝ) : Prop :=
  ∀ y ∈ range u, ∃ S : AffineSubspace ℝ (ℝ^n),
    u⁻¹' {y} = S ∧ Module.finrank ℝ S.direction = n - 1

/--
The conclusion to De Giorgi's conjecture: if $u : ℝ^n → ℝ$ is a bounded classical solution to
$Δ u + u - u^3 = 0$ satisfying $∂₁u > 0$ everywhere, then the level sets of $u$ are hyperplanes.
-/
def DeGiorgi_conclusion (n : ℕ) [NeZero n] : Prop :=
  ∀ u : ℝ^n → ℝ, (IsBoundedSolution u ∧ HasPositiveDeriv u) → HasHyperplaneLevelSets u

/--
De Giorgi's conjecture holds in dimension $n ≤ 8$.

The cases $n ≤ 3$ are `DeGiorgi_one`, `DeGiorgi_two` and `DeGiorgi_three`. The cases $4 ≤ n ≤ 8$
follow from `DeGiorgi_eight`.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_le_eight (hn : n ≤ 8) : (DeGiorgi_conclusion n) := by
  sorry

/--
In dimension $n ≥ 9$, the conclusion of De Giorgi's conjecture does not hold.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_ge_nine (hn : n ≥ 9) : ¬(DeGiorgi_conclusion n) := by
  sorry

/--
De Giorgi's conjecture trivially holds in dimension $n = 1$.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_one : (DeGiorgi_conclusion 1) := by
  intro u ⟨hu_sol, hu_deriv⟩ y hy
  obtain ⟨x, rfl⟩ := Set.mem_range.mp hy
  refine ⟨affineSpan ℝ {x}, ?_, ?_⟩
  · rw [AffineSubspace.coe_affineSpan_singleton, ← image_singleton]
    apply preimage_image_eq
    refine .of_comp_right (g := fun t ↦ EuclideanSpace.single 0 t) ?_ ?_
    · refine (strictMono_of_deriv_pos fun t ↦ ?_).injective
      specialize hu_deriv <| EuclideanSpace.single 0 t
      rw [(by simp : t = t + 0), ← deriv_comp_const_add, Function.comp_def]
      unfold lineDeriv at hu_deriv
      convert hu_deriv
      aesop
    · exact fun t ↦ ⟨t 0, by ext; simp; grind⟩
  · simp [direction_affineSpan]

/--
De Giorgi's conjecture holds in dimension $n = 2$.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_two : (DeGiorgi_conclusion 2) := by
  sorry

/--
De Giorgi's conjecture holds in dimension $n = 3$.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_three : (DeGiorgi_conclusion 3) := by
  sorry

/--
De Giorgi's conjecture holds in dimension $n = 4$.

This was proven independently by Liu, Luo, Wang, Wei, Wei, and Wu (arXiv:2609.21680, Theorem 1.2)
and by Chan, Fernández-Real, Figalli, Florit-Simon, and Serra (arXiv:2609.30194, Corollary 1.2).
Both show that bounded stable solutions in $ℝ^3$ are one-dimensional, which gives the case $n = 4$.
It also follows from `DeGiorgi_eight`.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_four : (DeGiorgi_conclusion 4) := by
  sorry

/--
De Giorgi's conjecture holds in dimension $n = 5$.

This follows from `DeGiorgi_eight`: a solution on $ℝ^5$ extends to $ℝ^8$ by making it constant in
the extra variables.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_five : (DeGiorgi_conclusion 5) := by
  sorry

/--
De Giorgi's conjecture holds in dimension $n = 6$.

This follows from `DeGiorgi_eight`: a solution on $ℝ^6$ extends to $ℝ^8$ by making it constant in
the extra variables.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_six : (DeGiorgi_conclusion 6) := by
  sorry

/--
De Giorgi's conjecture holds in dimension $n = 7$.

This follows from `DeGiorgi_eight`: a solution on $ℝ^7$ extends to $ℝ^8$ by making it constant in
the extra variables.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_seven : (DeGiorgi_conclusion 7) := by
  sorry

/--
De Giorgi's conjecture holds in dimension $n = 8$.

This was proven by OpenAI ("A positive resolution of De Giorgi's conjecture in dimension eight",
2026, Theorem 1.1). The paper assumes that $u$ takes values in $(-1, 1)$ and that $∂_8 u > 0$. A
bounded solution with $∂_1 u > 0$ satisfies this after a permutation of the coordinates, by the
maximum principle.
-/
@[category research solved, AMS 35]
theorem DeGiorgi_eight : (DeGiorgi_conclusion 8) := by
  sorry

end DeGiorgi
