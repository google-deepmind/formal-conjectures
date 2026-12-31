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
# Uniform bi-Lipschitz Euclidean embeddings under nonnegative Ricci curvature

For every dimension `n`, are there `N(n) > 0` and `D(n) > 0` such that every complete
`n`-dimensional Riemannian manifold with nonnegative Ricci curvature, equipped with its
Riemannian distance, admits a map `f` into Euclidean `N(n)`-space with constants `c, C > 0`
and `C / c < D(n)` satisfying
`c * d(x, y) ≤ dist(f x, f y) ≤ C * d(x, y)` for all `x, y`?

The original metric is essential: the known snowflake result for exponents strictly below `1`
does not establish the question at exponent `1`.

*Reference:* [mathoverflow/313888](https://mathoverflow.net/questions/313888), asked by
Vladimir Zolotov.

The statement is adapted from the LeftToSolve statement
`statements/mo-313888.lean`, contributed by `@OrcaWhisper`; attribution is retained.
-/

@[expose] public section

open Bundle Manifold
open scoped BigOperators Bundle ContDiff

namespace Mathoverflow313888

universe u

/-- Euclidean `n`-space. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The partial derivative in the direction of the `i`-th coordinate vector. -/
noncomputable def coordDerivative {n : ℕ} (f : Euclidean n → ℝ)
    (x : Euclidean n) (i : Fin n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The metric in the preferred chart at `p`, pulled back by the inverse chart.
Only values and derivatives on the open target of the chart are used. -/
noncomputable def metricInChart {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euclidean n) M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Euclidean n) p)]
    (p : M) (x : Euclidean n) : Matrix (Fin n) (Fin n) ℝ :=
  let invChart : Euclidean n → M := (chartAt (Euclidean n) p).symm
  let basisVector := fun i : Fin n =>
    mfderiv 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean n) invChart x (EuclideanSpace.single i 1)
  fun i j => inner ℝ (basisVector i) (basisVector j)

/-- The Levi-Civita Christoffel symbol with upper index `k` and lower indices `i, j`. -/
noncomputable def christoffel {n : ℕ} (g : Euclidean n → Matrix (Fin n) (Fin n) ℝ)
    (x : Euclidean n) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, ((g x)⁻¹ k l *
    (coordDerivative (fun y => g y j l) x i +
      coordDerivative (fun y => g y i l) x j -
      coordDerivative (fun y => g y i j) x l))

/-- The coordinate entries of the Ricci tensor. -/
noncomputable def ricci {n : ℕ} (g : Euclidean n → Matrix (Fin n) (Fin n) ℝ)
    (x : Euclidean n) (i j : Fin n) : ℝ :=
  ∑ k : Fin n,
    (coordDerivative (fun y => christoffel g y k i j) x k -
      coordDerivative (fun y => christoffel g y k i k) x j +
      ∑ l : Fin n,
        (christoffel g x k k l * christoffel g x l i j -
          christoffel g x k j l * christoffel g x l i k))

/-- In the chart at each point, the Ricci tensor is positive semidefinite. -/
def HasNonnegativeRicci (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Euclidean n) M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Euclidean n) p)] : Prop :=
  ∀ (p : M) (v : Euclidean n),
    let x := chartAt (Euclidean n) p p
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, ricci (metricInChart p) x i j * v i * v j

/-- The two distance bounds imply injectivity. Their ratio bounds the distortion. -/
def HasEmbeddingWithDistortionBelow (M : Type u) [MetricSpace M] (N : ℕ) (D : ℝ) : Prop :=
  ∃ (f : M → Euclidean N) (lower upper : ℝ),
    0 < lower ∧ 0 < upper ∧ upper / lower < D ∧
      ∀ x y : M, lower * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ upper * dist x y

/-- **MathOverflow 313888**: complete `n`-dimensional Riemannian manifolds with nonnegative
Ricci curvature admit uniform bi-Lipschitz embeddings into Euclidean space, with dimension and
distortion depending only on `n`. -/
@[category research open, question, AMS 51 53]
theorem mathoverflow_313888 :
    ∀ n : ℕ, ∃ N : ℕ, ∃ D : ℝ, 0 < N ∧ 0 < D ∧
      ∀ (M : Type u) [MetricSpace M] [SecondCountableTopology M] [CompleteSpace M]
        [ChartedSpace (Euclidean n) M] [IsManifold 𝓘(ℝ, Euclidean n) ⊤ M]
        [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Euclidean n) p)]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, Euclidean n) ⊤ (Euclidean n)
          (fun p : M => TangentSpace 𝓘(ℝ, Euclidean n) p)]
        [IsRiemannianManifold 𝓘(ℝ, Euclidean n) M],
        HasNonnegativeRicci n M → HasEmbeddingWithDistortionBelow M N D := by
  sorry

end Mathoverflow313888
