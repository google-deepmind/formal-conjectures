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
# The stable Bernstein problem, properly embedded case

A complete, two-sided, stable minimal hypersurface of $\mathbb{R}^{n+1}$ is a hyperplane when
$n ≤ 6$. The bound is sharp: for $n ≥ 7$ there are stable minimal hypersurfaces that are not flat.

The literature states the problem for complete immersed hypersurfaces. This file states the special
case of properly embedded hypersurfaces $M ⊆ \mathbb{R}^{n+1}$, because Mathlib has no area measure
or second fundamental form for immersions. It has the same answer in every dimension: the proofs
cover immersions, and the counterexamples are properly embedded. The general immersed statement is
not stated here.

The hypersurfaces are described in the analytic
form of Schoen, Simon and Yau. Minimal means that the mean curvature $H$ vanishes. Stable means
$\int_M |A|^2 φ^2 ≤ \int_M |∇_M φ|^2$ for every smooth compactly supported $φ$, where $A$ is the
second fundamental form and the area measure is `μHE[n]`. The curvatures are computed from the
derivative of a smooth unit normal field `ν` along the tangent space $ν(x)^⊥$.

## Existing results
- $n = 2$: do Carmo and Peng, Fischer-Colbrie and Schoen, Pogorelov.
- $n = 3$: Chodosh and Li; independently Catino, Mastrolia and Roncoroni.
- $n = 4$: Chodosh, Li, Minter and Stryker.
- $n = 5$: Mazet.
- $n = 6$: claimed by Hong, Li and Wang (preprint, 2026).
- $n ≥ 7$: false. The smooth leaves of the Hardt–Simon foliation of the Simons cone are
  area-minimizing in $\mathbb{R}^8$; the Bombieri–De Giorgi–Giusti minimal graphs give examples
  in $\mathbb{R}^9$; products with lines give all higher dimensions.

## References
* [do Carmo, Peng](https://doi.org/10.1090/S0273-0979-1979-14689-5), Bull. AMS 1 (1979).
* [Fischer-Colbrie, Schoen](https://doi.org/10.1002/cpa.3160330206), CPAM 33 (1980).
* [Schoen, Simon, Yau](https://doi.org/10.1007/BF02392104), Acta Math. 134 (1975).
* [Bombieri, De Giorgi, Giusti](https://doi.org/10.1007/BF01404309), Invent. Math. 7 (1969).
* [Hardt, Simon](https://doi.org/10.1515/crll.1985.362.102), J. Reine Angew. Math. 362 (1985).
* [Chodosh, Li](https://arxiv.org/abs/2108.11462), arXiv:2108.11462.
* [Catino, Mastrolia, Roncoroni](https://arxiv.org/abs/2209.10500), arXiv:2209.10500.
* [Chodosh, Li, Minter, Stryker](https://arxiv.org/abs/2401.01492), arXiv:2401.01492.
* [Mazet](https://arxiv.org/abs/2405.14676), arXiv:2405.14676.
* [Hong, Li, Wang](https://arxiv.org/abs/2609.15720), arXiv:2609.15720.
* [Chodosh, survey](https://arxiv.org/abs/2510.04481), arXiv:2510.04481.
-/

@[expose] public section

open MeasureTheory Metric Asymptotics Filter Topology
open scoped InnerProductSpace ContDiff

namespace StableBernsteinProblem

variable {n : ℕ}

/-- Euclidean space `ℝⁿ⁺¹`, the ambient space of an `n`-dimensional hypersurface. -/
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- `M` is a smooth embedded hypersurface: for every `p ∈ M` there are a radius `r > 0`, a unit
vector `e`, an open set `U` of the hyperplane `e⊥` and a smooth `f : e⊥ → ℝ` such that, inside
the ball `B(p, r)`, `M` is the graph `{y + f y • e | y ∈ U}`. -/
def IsSmoothHypersurface (M : Set (Ambient n)) : Prop :=
  ∀ p ∈ M, ∃ r > (0 : ℝ), ∃ e : Ambient n, ‖e‖ = 1 ∧
    ∃ U : Set (ℝ ∙ e)ᗮ, IsOpen U ∧
    ∃ f : (ℝ ∙ e)ᗮ → ℝ, ContDiff ℝ ∞ f ∧
      M ∩ ball p r = (fun y : (ℝ ∙ e)ᗮ => (y : Ambient n) + f y • e) '' U ∩ ball p r

/-- `ν` is a smooth unit normal field along `M`: it is smooth on an open set containing `M`, and at
each `x ∈ M` it has norm one and `⟪z - x, ν x⟫ = o(‖z - x‖)` as `z → x` in `M`. -/
def IsSmoothUnitNormal (M : Set (Ambient n)) (ν : Ambient n → Ambient n) : Prop :=
  (∃ U : Set (Ambient n), IsOpen U ∧ M ⊆ U ∧ ContDiffOn ℝ ∞ ν U) ∧
    (∀ x ∈ M, ‖ν x‖ = 1) ∧
    ∀ x ∈ M, (fun z => ⟪z - x, ν x⟫_ℝ) =o[𝓝[M] x] (fun z => z - x)

/-- An orthonormal basis of the tangent space `ν(x)⊥`. -/
noncomputable abbrev tangentBasis (ν : Ambient n → Ambient n) (x : Ambient n) :=
  stdOrthonormalBasis ℝ (ℝ ∙ ν x)ᗮ

/-- `|A|²` at `x`: the squared norm of the second fundamental form. -/
noncomputable def sqNormSecondFundamentalForm (ν : Ambient n → Ambient n) (x : Ambient n) : ℝ :=
  ∑ i, ‖fderiv ℝ ν x (tangentBasis ν x i)‖ ^ 2

/-- The mean curvature at `x`: the trace of `Dν(x)` on the tangent space. -/
noncomputable def meanCurvature (ν : Ambient n → Ambient n) (x : Ambient n) : ℝ :=
  ∑ i, ⟪fderiv ℝ ν x (tangentBasis ν x i), (tangentBasis ν x i : Ambient n)⟫_ℝ

/-- `|∇_M φ|²` at `x`: the squared norm of the tangential gradient of `φ`. -/
noncomputable def sqNormTangentialGradient (ν : Ambient n → Ambient n) (φ : Ambient n → ℝ)
    (x : Ambient n) : ℝ :=
  ∑ i, (fderiv ℝ φ x (tangentBasis ν x i)) ^ 2

/-- `M` is minimal: its mean curvature vanishes. -/
def IsMinimal (M : Set (Ambient n)) (ν : Ambient n → Ambient n) : Prop :=
  ∀ x ∈ M, meanCurvature ν x = 0

/-- `M` is stable: the stability inequality `∫_M |A|² φ² ≤ ∫_M |∇_M φ|²` holds for every smooth,
compactly supported `φ`, with the `n`-dimensional Euclidean Hausdorff measure as area. -/
def IsStable (M : Set (Ambient n)) (ν : Ambient n → Ambient n) : Prop :=
  ∀ φ : Ambient n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x in M, sqNormSecondFundamentalForm ν x * φ x ^ 2 ∂μHE[n] ≤
      ∫ x in M, sqNormTangentialGradient ν φ x ∂μHE[n]

/-- `M` is an affine hyperplane of `ℝⁿ⁺¹`. -/
def IsHyperplane (M : Set (Ambient n)) : Prop :=
  ∃ S : AffineSubspace ℝ (Ambient n), Module.finrank ℝ S.direction = n ∧ M = S

/-- The stable Bernstein property for properly embedded hypersurfaces, in dimension `n`: every closed, connected, smooth embedded
hypersurface of `ℝⁿ⁺¹` with a smooth unit normal that is minimal and stable is a hyperplane.
True for `n ≤ 5`, claimed for `n = 6` (Hong–Li–Wang 2026), false for `n ≥ 7`. -/
def EmbeddedStableBernstein (n : ℕ) : Prop :=
  ∀ (M : Set (Ambient n)) (ν : Ambient n → Ambient n),
    IsClosed M → IsConnected M → IsSmoothHypersurface M → IsSmoothUnitNormal M ν →
      IsMinimal M ν → IsStable M ν → IsHyperplane M

/-- Sanity check: a hyperplane `{x | ⟪e, x⟫ = c}`, with its constant unit normal `e`, satisfies
every hypothesis of `EmbeddedStableBernstein`. So the hypotheses are not contradictory. -/
@[category test, AMS 49 53]
theorem hyperplane_satisfies (e : Ambient n) (he : ‖e‖ = 1) (c : ℝ) :
    let M := {x : Ambient n | ⟪e, x⟫_ℝ = c}
    IsClosed M ∧ IsConnected M ∧ IsSmoothHypersurface M ∧
      IsSmoothUnitNormal M (fun _ => e) ∧ IsMinimal M (fun _ => e) ∧
      IsStable M (fun _ => e) := by
  intro M
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  -- `M` is the graph of the constant `c` over `e⊥`
  have hgraph : M = (fun y : (ℝ ∙ e)ᗮ => (y : Ambient n) + c • e) '' Set.univ := by
    ext x
    simp only [M, Set.mem_ofPred_eq, Set.image_univ, Set.mem_range]
    constructor
    · intro hx
      have hy : x - c • e ∈ (ℝ ∙ e)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          inner_smul_right, hx, hee]
        ring
      exact ⟨⟨x - c • e, hy⟩, by simp⟩
    · rintro ⟨y, rfl⟩
      have hy := (Submodule.mem_orthogonal_singleton_iff_inner_right).1 y.2
      rw [inner_add_right, hy, inner_smul_right, hee]
      ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  · refine ⟨⟨c • e, ?_⟩, ?_⟩
    · show ⟪e, c • e⟫_ℝ = c
      rw [inner_smul_right, hee, mul_one]
    · rw [hgraph]
      exact isPreconnected_univ.image _ (by fun_prop)
  · intro p _
    refine ⟨1, one_pos, e, he, Set.univ, isOpen_univ, fun _ => c, contDiff_const, ?_⟩
    rw [← hgraph]
  · refine ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩,
      fun _ _ => he, fun x hx => ?_⟩
    refine (isLittleO_zero (fun z => z - x) (𝓝[M] x)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : ⟪e, z⟫_ℝ = c := hz
    have hx' : ⟪e, x⟫_ℝ = c := hx
    rw [real_inner_comm, inner_sub_right, hz', hx', sub_self]
  · intro x _
    simp [meanCurvature]
  · intro φ _ _
    have h0 : ∀ x, sqNormSecondFundamentalForm (fun _ : Ambient n => e) x * φ x ^ 2 = 0 := by
      intro x
      simp [sqNormSecondFundamentalForm]
    simp only [h0, integral_zero]
    exact integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Embedded stable Bernstein holds for $n ≤ 6$: a closed, connected, smooth embedded, two-sided, stable
minimal hypersurface of $\mathbb{R}^{n+1}$ is a hyperplane. -/
@[category research open, AMS 49 53]
theorem embeddedStableBernstein_le_six (hn : n ≤ 6) : EmbeddedStableBernstein n := by
  sorry

/-- Embedded stable Bernstein holds in $\mathbb{R}^3$ (do Carmo–Peng, Fischer-Colbrie–Schoen, Pogorelov). -/
@[category research solved, AMS 49 53]
theorem embeddedStableBernstein_two : EmbeddedStableBernstein 2 := by
  sorry

/-- Embedded stable Bernstein holds in $\mathbb{R}^4$ (Chodosh–Li; Catino–Mastrolia–Roncoroni). -/
@[category research solved, AMS 49 53]
theorem embeddedStableBernstein_three : EmbeddedStableBernstein 3 := by
  sorry

/-- Embedded stable Bernstein holds in $\mathbb{R}^5$ (Chodosh–Li–Minter–Stryker). -/
@[category research solved, AMS 49 53]
theorem embeddedStableBernstein_four : EmbeddedStableBernstein 4 := by
  sorry

/-- Embedded stable Bernstein holds in $\mathbb{R}^6$ (Mazet). -/
@[category research solved, AMS 49 53]
theorem embeddedStableBernstein_five : EmbeddedStableBernstein 5 := by
  sorry

/-- Embedded stable Bernstein in $\mathbb{R}^7$, the last open case. -/
@[category research open, AMS 49 53]
theorem embeddedStableBernstein_six : EmbeddedStableBernstein 6 := by
  sorry

/-- Embedded stable Bernstein fails for $n ≥ 7$ (Hardt–Simon, Bombieri–De Giorgi–Giusti). -/
@[category research solved, AMS 49 53]
theorem not_embeddedStableBernstein_of_seven_le (hn : 7 ≤ n) : ¬ EmbeddedStableBernstein n := by
  sorry

end StableBernsteinProblem
