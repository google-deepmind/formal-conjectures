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
# The smooth four-dimensional Schoenflies problem

*References:*
* [Open Problem Garden](https://openproblemgarden.org/op/smooth_4_dimensional_schoenflies_problem)
* [Ga24] D. Gabai, *3-spheres in the 4-sphere and pseudo-isotopies of $S^1 \times S^3$*,
  [arXiv:2212.02004](https://arxiv.org/abs/2212.02004).
* [Sc84] M. Scharlemann, *The four-dimensional Schoenflies conjecture is true for genus two
  imbeddings*, Topology **23** (1984), 211–217.
-/

@[expose] public section

open Manifold
open scoped Manifold ContDiff

namespace SmoothSchoenfliesFour

/-- The unit $n$-sphere in $\mathbb{R}^{n+1}$. -/
noncomputable abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The equatorial inclusion of the unit $3$-sphere into the unit $4$-sphere, sending
$(x_0,x_1,x_2,x_3)$ to $(x_0,x_1,x_2,x_3,0)$. -/
noncomputable def equatorialInclusion (x : Sphere 3) : Sphere 4 :=
  ⟨(EuclideanSpace.equiv (Fin 5) ℝ).symm fun i =>
      if h : (i : ℕ) < 4 then (x : EuclideanSpace ℝ (Fin 4)) ⟨i, h⟩ else 0, by
    have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    let y : EuclideanSpace ℝ (Fin 5) :=
      (EuclideanSpace.equiv (Fin 5) ℝ).symm fun i =>
        if h : (i : ℕ) < 4 then (x : EuclideanSpace ℝ (Fin 4)) ⟨i, h⟩ else 0
    have hsum : ∑ i : Fin 5, (y i) ^ 2 = ∑ i : Fin 4, ((x : EuclideanSpace ℝ (Fin 4)) i) ^ 2 := by
      simp [y, Fin.sum_univ_castSucc]
    have hsq : ‖y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, hsum, ← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
    have : ‖y‖ = 1 := by
      nlinarith [norm_nonneg y, hsq]
    exact mem_sphere_zero_iff_norm.mpr this⟩

/-- A smoothly embedded $3$-sphere in the $4$-sphere is unknotted if some diffeomorphism of the
$4$-sphere carries its image onto the equatorial $3$-sphere. -/
def IsUnknotted (f : Sphere 3 → Sphere 4) : Prop :=
  ∃ Φ : Sphere 4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere 4, Φ '' Set.range f = Set.range equatorialInclusion

/--
The smooth four-dimensional Schoenflies problem: every smooth embedding of the $3$-sphere into
the $4$-sphere is unknotted.

Equivalently, both complementary closures of the embedded sphere are diffeomorphic to the closed
$4$-ball. The topological form is a theorem of Mazur and Brown. The smooth form remains open.
The claimed 2026 disproof of the smooth four-dimensional Poincaré conjecture does not settle it.
-/
@[category research open, AMS 57]
theorem smooth_schoenflies_four :
    ∀ f : Sphere 3 → Sphere 4, IsSmoothEmbedding (𝓡 3) (𝓡 4) ∞ f → IsUnknotted f := by
  sorry

/-- The identity is a smooth embedding of the $4$-sphere. -/
@[category test, AMS 57]
theorem isSmoothEmbedding_id_sphere_four :
    IsSmoothEmbedding (𝓡 4) (𝓡 4) ∞ (id : Sphere 4 → Sphere 4) :=
  IsSmoothEmbedding.id

/-- The equatorial inclusion is injective. -/
@[category test, AMS 57]
theorem equatorialInclusion_injective : Function.Injective equatorialInclusion := by
  intro x y h
  apply Subtype.ext
  ext i
  have hi := congrArg (fun z : Sphere 4 => (z : EuclideanSpace ℝ (Fin 5)) (Fin.castSucc i)) h
  simpa [equatorialInclusion, Fin.castSucc] using hi

/-- The equatorial inclusion is continuous. -/
@[category test, AMS 57]
theorem equatorialInclusion_continuous : Continuous equatorialInclusion := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  by_cases h : (i : ℕ) < 4
  · simp only [h, ↓reduceDIte]
    exact (EuclideanSpace.proj (⟨i, h⟩ : Fin 4)).continuous.comp continuous_subtype_val
  · simp [h]
    exact continuous_const

/-- The identity diffeomorphism unknots the equatorial $3$-sphere. -/
@[category test, AMS 57]
theorem equatorialInclusion_isUnknotted : IsUnknotted equatorialInclusion := by
  refine ⟨Diffeomorph.refl (𝓡 4) (Sphere 4) ∞, ?_⟩
  change id '' Set.range equatorialInclusion = Set.range equatorialInclusion
  simp

/-- The equatorial inclusion lands in the equatorial hyperplane. -/
@[category test, AMS 57]
theorem equatorialInclusion_last_coord (x : Sphere 3) :
    (equatorialInclusion x : EuclideanSpace ℝ (Fin 5)) 4 = 0 := by
  simp [equatorialInclusion]

end SmoothSchoenfliesFour
