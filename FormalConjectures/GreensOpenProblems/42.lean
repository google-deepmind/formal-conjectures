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
# Green's Open Problem 42

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.42)
- [CoEl03] Cohn, Henry, and Noam Elkies. "New upper bounds on sphere packings I."
  Annals of Mathematics (2003): 689-714.
- [Vi17] Viazovska, Maryna S. "The sphere packing problem in dimension 8."
  Annals of mathematics (2017): 991-1015.
- [CKM17] Cohn, H., Kumar, A., Miller, S., Radchenko, D., & Viazovska, M. (2017).
  The sphere packing problem in dimension 24. Annals of mathematics, 185(3), 1017-1033.
- [Sa21] Sardari, Naser Talebizadeh. "Higher Fourier interpolation on the plane."
  arXiv preprint arXiv:2102.08753 (2021).
- [OAI26a] OpenAI, *A sharp Fourier certificate for planar circle packing*.
  OpenAI Math Release preprint (2026).
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf

-/

@[expose] public section

open Real Complex MeasureTheory
open scoped EuclideanGeometry FourierTransform

namespace Green42

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasureSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- The real-valued Fourier transform used in the Cohn--Elkies conditions.
For real radial admissible functions, the complex Fourier transform is expected
to be real-valued; we take `.re` to expose the real scalar used in the inequality.

**Convention:** Mathlib's `𝓕 f w` expands to $\int e^{-2\pi i \langle v, w \rangle} f(v) dv$, which
matches [CoEl03]'s $\hat{f}(t) = \int f(x) e^{-2\pi i \langle x, t \rangle} dx$.
-/
noncomputable def fHat (f : V → ℝ) (t : V) : ℝ :=
  (𝓕 (fun x ↦ (f x : ℂ)) t).re

/--
Definition 2.1 from [CoEl03]: A function is admissible if it is continuous and both the function
and its Fourier transform decay sufficiently fast. Continuity is essential: changing `f` at a
single point leaves `fHat f` unchanged, so without it every positive bound would be achievable.
-/
def CohnElkiesAdmissible (f : V → ℝ) : Prop :=
  Continuous f ∧ ∃ C > 0, ∃ δ > 0,
    (∀ x : V, |f x| ≤ C / (1 + ‖x‖) ^ ((Module.finrank ℝ V : ℝ) + δ)) ∧
    (∀ t : V, |fHat f t| ≤ C / (1 + ‖t‖) ^ ((Module.finrank ℝ V : ℝ) + δ))

/--
The structural rules a function must satisfy to successfully pass through
the Cohn-Elkies scheme and generate *some* valid upper bound.
-/
def SatisfiesCohnElkiesScheme (f : V → ℝ) : Prop :=
  CohnElkiesAdmissible f ∧
  (∀ x y : V, ‖x‖ = ‖y‖ → f x = f y) ∧ -- Radial symmetry
  (∀ x : V, 2 ≤ ‖x‖ → f x ≤ 0) ∧       -- Spatial constraint (minimum distance 2)
  (∀ t : V, 0 ≤ fHat f t) ∧            -- Frequency positivity
  (0 < fHat f 0) ∧                     -- Non-zero frequency at the origin
  (0 < f 0)                            -- Positive value at the origin

/--
The statement that there exists a function in dimension `d` satisfying the Cohn-Elkies
scheme which achieves the center density bound `bound`.
-/
def CohnElkiesOptimal (d : ℕ) (bound : ℝ) : Prop :=
  ∃ f : ℝ^d → ℝ,
    SatisfiesCohnElkiesScheme f ∧
    f 0 / fHat f 0 = bound

set_option linter.style.formal_proof_palomar false in
/--
Can the Cohn-Elkies scheme be used to prove the optimal bound for circle-packings in 2 dimensions?

The answer is "yes". This was proved by an internal OpenAI model in September 2026 [OAI26a]; see
the linked Lean proof, which constructs a radial Schwartz certificate normalised to minimum
distance $1$.
-/
@[category research solved, question, AMS 51 52, formal_proof using lean4 at
  "https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/PlanarPacking/Main.lean#L32"]
theorem green_42 :
    CohnElkiesOptimal 2 (Real.sqrt 3 / 6) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- [CoEl03] proved this when $d = 1$. -/
@[category research solved, AMS 51 52, formal_proof using lean4 at "https://github.com/synsis/CanonLeanBridge/blob/affe99b1a63317c82ee51d388142d1a00949022c/proofs/Green42_DimensionOne/Bridge_Green42_DimensionOne.lean"]
theorem green_42.variants.dimension_one :
    CohnElkiesOptimal 1 (1 / 2) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- [Vi17] established the case $d = 8$. -/
@[category research solved, AMS 51 52, formal_proof using lean4 at "https://github.com/math-inc/Sphere-Packing-Lean/blob/main/SpherePacking/Dim8/MainTheorem.lean"]
theorem green_42.variants.dimension_eight :
    CohnElkiesOptimal 8 (1 / 16) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- In [CKM17], [Vi17] was adapted to $d = 24$. -/
@[category research solved, AMS 51 52, formal_proof using lean4 at "https://github.com/math-inc/Sphere-Packing-Lean/blob/main/SpherePacking/Dim24/MainTheorem.lean"]
theorem green_42.variants.dimension_twenty_four :
    CohnElkiesOptimal 24 1 := by
  sorry

end Green42
