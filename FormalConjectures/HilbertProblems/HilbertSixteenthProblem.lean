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
# Hilbert's sixteenth problem (limit cycles)

Hilbert's sixteenth problem, posed in 1900, has two parts. The first asks for the possible
relative positions of the ovals of a real algebraic plane curve. The second, formalized here,
concerns planar polynomial vector fields
$$\dot x = P(x, y), \qquad \dot y = Q(x, y),$$
where $P, Q \in \mathbb{R}[x, y]$ have degree at most $n$. A *limit cycle* of such a vector field
is a periodic orbit that is isolated in the set of all periodic orbits. The *Hilbert number*
$H(n)$ is the supremum of the number of limit cycles over all planar polynomial vector fields of
degree at most $n$. The problem asks whether $H(n)$ is finite for every $n$, and if so, to find
bounds for it.

By the finiteness theorem of Ilyashenko and Écalle, every individual polynomial vector field has
finitely many limit cycles. The uniform statement is known for $n \le 1$: linear vector fields
have no limit cycles. For every $n \ge 2$ it is open whether $H(n) < \infty$. It is known that
$H(2) \ge 4$ and that $H(n)$ grows at least like $n^2 \log n$. Recent preprints have claimed
proofs of uniform finiteness (including an OpenAI September 2026 preprint and a December 2026
preprint); these claims have not yet been established as accepted proofs, so the problem is
retained as open.

We represent points of the plane by functions `Fin 2 → ℝ`, and we call a periodic orbit isolated
if some open neighbourhood of it (in the plane) contains no other periodic orbit.

*References:*
- D. Hilbert, *Mathematische Probleme*, Nachr. Ges. Wiss. Göttingen (1900), 253–297.
- [Wikipedia, Hilbert's sixteenth problem](https://en.wikipedia.org/wiki/Hilbert%27s_sixteenth_problem)
- Yu. Ilyashenko, *Finiteness theorems for limit cycles*, Transl. Math. Monogr. 94, AMS, 1991.
- [google-deepmind/formal-conjectures issue #1805](https://github.com/google-deepmind/formal-conjectures/issues/1805)
- [OpenAI preprint (September 2026)](https://github.com/openai/math/tree/main/preprints/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026)
- [December 2026 preprint](https://hexagonmath.org/pdf/2612.02523v1)
-/

@[expose] public section

open MvPolynomial

namespace HilbertSixteenthProblem

/-- A planar polynomial vector field $\dot x = P(x, y)$, $\dot y = Q(x, y)$. -/
structure PlanarPolynomialVectorField where
  /-- The first component $P$ of the vector field. -/
  P : MvPolynomial (Fin 2) ℝ
  /-- The second component $Q$ of the vector field. -/
  Q : MvPolynomial (Fin 2) ℝ

/-- The value of the vector field `V` at the point `z`. -/
noncomputable def PlanarPolynomialVectorField.eval (V : PlanarPolynomialVectorField)
    (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![MvPolynomial.eval z V.P, MvPolynomial.eval z V.Q]

/-- `V` has degree at most `n` if both of its components have total degree at most `n`. -/
def PlanarPolynomialVectorField.DegreeLE (V : PlanarPolynomialVectorField) (n : ℕ) : Prop :=
  V.P.totalDegree ≤ n ∧ V.Q.totalDegree ≤ n

/-- `γ` is a trajectory of `V` if $\gamma'(t) = V(\gamma(t))$ for all `t`. -/
def IsTrajectory (V : PlanarPolynomialVectorField) (γ : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t, HasDerivAt γ (V.eval (γ t)) t

/-- `Γ` is a periodic orbit of `V` if it is the image of a non-constant periodic trajectory. -/
def IsPeriodicOrbit (V : PlanarPolynomialVectorField) (Γ : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (γ : ℝ → Fin 2 → ℝ) (T : ℝ), 0 < T ∧ IsTrajectory V γ ∧ (∀ t, γ (t + T) = γ t) ∧
    (∃ s t, γ s ≠ γ t) ∧ Γ = Set.range γ

/-- A *limit cycle* of `V` is a periodic orbit that is isolated among the periodic orbits of `V`:
some open neighbourhood of it contains no other periodic orbit. -/
def IsLimitCycle (V : PlanarPolynomialVectorField) (Γ : Set (Fin 2 → ℝ)) : Prop :=
  IsPeriodicOrbit V Γ ∧ ∃ U : Set (Fin 2 → ℝ), IsOpen U ∧ Γ ⊆ U ∧
    ∀ Γ', IsPeriodicOrbit V Γ' → Γ' ⊆ U → Γ' = Γ

/-- The set of limit cycles of `V`. -/
def limitCycles (V : PlanarPolynomialVectorField) : Set (Set (Fin 2 → ℝ)) :=
  {Γ | IsLimitCycle V Γ}

/--
**Hilbert's sixteenth problem, second part (finiteness of the Hilbert numbers).** For every
`n`, there is a finite bound on the number of limit cycles of planar polynomial vector fields of
degree at most `n`. Equivalently, the Hilbert number $H(n)$ is finite for every `n`.
-/
@[category research open, AMS 34 37]
theorem hilbert_sixteenth_problem_limit_cycles (n : ℕ) :
    ∃ H : ℕ, ∀ V : PlanarPolynomialVectorField, V.DegreeLE n → (limitCycles V).encard ≤ (H : ℕ∞) := by
  sorry

/-! ### Sanity checks -/

/-- The zero vector field. -/
noncomputable def zeroField : PlanarPolynomialVectorField := ⟨0, 0⟩

/-- The zero vector field has degree at most `n` for every `n`. -/
@[category test, AMS 34 37]
theorem zeroField_degreeLE (n : ℕ) : zeroField.DegreeLE n := by
  simp [PlanarPolynomialVectorField.DegreeLE, zeroField]

/-- Every trajectory of the zero vector field is constant. -/
@[category test, AMS 34 37]
theorem isTrajectory_zeroField_const {γ : ℝ → Fin 2 → ℝ} (hγ : IsTrajectory zeroField γ)
    (s t : ℝ) : γ s = γ t := by
  have hd : ∀ u, HasDerivAt γ 0 u := by
    intro u
    have := hγ u
    have h0 : zeroField.eval (γ u) = 0 := by
      funext i; fin_cases i <;> simp [PlanarPolynomialVectorField.eval, zeroField]
    rwa [h0] at this
  exact is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
    (fun u ↦ (hd u).deriv) s t

/-- The zero vector field has no periodic orbits. -/
@[category test, AMS 34 37]
theorem not_isPeriodicOrbit_zeroField (Γ : Set (Fin 2 → ℝ)) : ¬ IsPeriodicOrbit zeroField Γ := by
  rintro ⟨γ, T, -, hγ, -, ⟨s, t, hst⟩, -⟩
  exact hst (isTrajectory_zeroField_const hγ s t)

/-- The zero vector field has no limit cycles. -/
@[category test, AMS 34 37]
theorem limitCycles_zeroField : limitCycles zeroField = ∅ := by
  ext Γ
  simp only [limitCycles, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ not_isPeriodicOrbit_zeroField Γ h.1

/-- Every limit cycle is a periodic orbit. -/
@[category test, AMS 34 37]
theorem IsLimitCycle.isPeriodicOrbit {V : PlanarPolynomialVectorField} {Γ : Set (Fin 2 → ℝ)}
    (h : IsLimitCycle V Γ) : IsPeriodicOrbit V Γ :=
  h.1

/-- The linear vector field $\dot x = -y$, $\dot y = x$, whose trajectories are circles centred
at the origin. -/
noncomputable def rotationField : PlanarPolynomialVectorField := ⟨-X 1, X 0⟩

/-- The rotation field has degree at most `1`. -/
@[category test, AMS 34 37]
theorem rotationField_degreeLE : rotationField.DegreeLE 1 := by
  constructor
  · simp only [rotationField, totalDegree_neg]
    exact (totalDegree_X _).le
  · exact (totalDegree_X _).le

/-- The circle of radius `r` centred at the origin, parametrized by
$t \mapsto (r \cos t, r \sin t)$, is a trajectory of the rotation field. -/
@[category test, AMS 34 37]
theorem isTrajectory_rotationField_circle (r : ℝ) :
    IsTrajectory rotationField (fun t ↦ ![r * Real.cos t, r * Real.sin t]) := by
  intro t
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun s ↦ r * Real.cos s) _ t
    have hval : rotationField.eval ![r * Real.cos t, r * Real.sin t]
        ((fun i ↦ i) ⟨0, by norm_num⟩) = -(r * Real.sin t) := by
      simp [PlanarPolynomialVectorField.eval, rotationField]
    rw [hval]
    simpa [mul_neg] using (Real.hasDerivAt_cos t).const_mul r
  · show HasDerivAt (fun s ↦ r * Real.sin s) _ t
    have hval : rotationField.eval ![r * Real.cos t, r * Real.sin t]
        ((fun i ↦ i) ⟨1, by norm_num⟩) = r * Real.cos t := by
      simp [PlanarPolynomialVectorField.eval, rotationField]
    rw [hval]
    simpa using (Real.hasDerivAt_sin t).const_mul r

/-- The circle of radius `r > 0` is a periodic orbit of the rotation field. -/
@[category test, AMS 34 37]
theorem isPeriodicOrbit_rotationField_circle {r : ℝ} (hr : 0 < r) :
    IsPeriodicOrbit rotationField (Set.range fun t ↦ ![r * Real.cos t, r * Real.sin t]) := by
  refine ⟨_, 2 * Real.pi, by positivity, isTrajectory_rotationField_circle r, fun t ↦ ?_,
    ⟨0, Real.pi, ?_⟩, rfl⟩
  · funext i
    fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro h
    have := congrFun h 0
    simp at this
    linarith

/-- The rotation field, being linear, has degree at most `n` for every `n ≥ 1`. -/
@[category test, AMS 34 37]
theorem rotationField_degreeLE_of_pos {n : ℕ} (hn : 1 ≤ n) : rotationField.DegreeLE n :=
  ⟨rotationField_degreeLE.1.trans hn, rotationField_degreeLE.2.trans hn⟩

end HilbertSixteenthProblem
