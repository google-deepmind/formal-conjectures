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
# The Birkhoff–Poritsky billiard conjecture

Let $\Omega \subset \mathbb{R}^2$ be a bounded strictly convex domain with smooth boundary. The
billiard map sends an oriented chord to the next chord by the optical reflection law. The map is
integrable near the boundary when a neighborhood of the boundary is foliated by convex caustics,
or equivalently when the billiard map admits a nonconstant smooth first integral near glancing
angles.

The Birkhoff–Poritsky conjecture asserts that if the billiard map is integrable, then the boundary
is an ellipse.

The algebraic form of the conjecture, with polynomial integrals, is known. The conjecture is also
known for centrally symmetric tables under a total integrability hypothesis, and locally near
ellipses. The global conjecture for arbitrary smooth strictly convex planar domains remains open.

*References:*
- [Bi27] G. D. Birkhoff, *Dynamical Systems*, AMS Colloquium Publications **9**, 1927.
- [Po50] H. Poritsky, *The billiard ball problem on a table with a convex boundary — an
  illustrative dynamical problem*, Ann. of Math. **51** (1950), 446–470.
- [KS18] V. Kaloshin and A. Sorrentino, *On the local Birkhoff conjecture for convex billiards*,
  Ann. of Math. **188** (2018), 315–380.
- [BM22] M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric
  billiard tables*, Ann. of Math. **196** (2022), 389–413.
- [BM25] M. Bialy and A. E. Mironov, *Integrable Billiards and Related Topics*, 2025.
  arXiv:2510.03790.
- [Ko26] I. Koval, *Local strong Birkhoff conjecture and local spectral uniqueness of almost every
  ellipse*, Invent. Math. **244** (2026), 221–298.
-/

@[expose] public section

namespace BirkhoffBilliardConjecture

/-- A subset of the plane is an ellipse when it is the level set $Q(p - c) = 1$ of a positive
definite quadratic form. -/
def IsEllipse (S : Set (ℝ × ℝ)) : Prop :=
  ∃ (c : ℝ × ℝ) (A B C : ℝ),
    0 < A ∧ 0 < C ∧ 0 < A * C - B ^ 2 ∧
      S = {p | A * (p.1 - c.1) ^ 2 + 2 * B * (p.1 - c.1) * (p.2 - c.2) +
        C * (p.2 - c.2) ^ 2 = 1}

/-- A bounded strictly convex billiard table with smooth boundary and billiard map. -/
structure SmoothStrictlyConvexTable where
  /-- The billiard domain. -/
  domain : Set (ℝ × ℝ)
  convex : Convex ℝ domain
  strictConvex : StrictConvex ℝ domain
  bounded : Bornology.IsBounded domain
  /-- A smooth parametrization of the boundary. -/
  curve : ℝ → ℝ × ℝ
  curve_smooth : ContDiff ℝ ⊤ curve
  /-- The boundary of the table. -/
  boundary : Set (ℝ × ℝ)
  boundary_eq : boundary = Set.range curve
  /-- The billiard map on boundary parameter and angle of reflection. -/
  billiard : ℝ → ℝ → ℝ × ℝ

/-- The billiard is integrable near the boundary when it admits a nonconstant smooth first
integral on a collar of glancing angles. -/
def IsBirkhoffIntegrable (T : SmoothStrictlyConvexTable) : Prop :=
  ∃ (ε : ℝ) (I : ℝ → ℝ → ℝ),
    0 < ε ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ => I p.1 p.2) ∧
      (∀ s θ, 0 < θ → θ < ε →
        I (T.billiard s θ).1 (T.billiard s θ).2 = I s θ) ∧
      ∃ s θ, 0 < θ ∧ θ < ε ∧ deriv (I s) θ ≠ 0

/-- The unit circle is an ellipse. -/
@[category test, AMS 37 52]
theorem isEllipse_unitCircle : IsEllipse {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  refine ⟨(0, 0), 1, 0, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  ext p
  simp

/-- Every axis-aligned ellipse is an ellipse. -/
@[category test, AMS 37 52]
theorem isEllipse_axisAligned {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsEllipse {p : ℝ × ℝ | p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 = 1} := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha.ne'
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb.ne'
  refine ⟨(0, 0), 1 / a ^ 2, 0, 1 / b ^ 2, one_div_pos.mpr ha2, one_div_pos.mpr hb2, ?_, ?_⟩
  · have : 0 < (1 / a ^ 2) * (1 / b ^ 2) := mul_pos (one_div_pos.mpr ha2) (one_div_pos.mpr hb2)
    simpa using this
  · ext p
    simp [div_eq_mul_inv, mul_comm]

/-- A translate of an ellipse is an ellipse. -/
@[category test, AMS 37 52]
theorem isEllipse_translate {S : Set (ℝ × ℝ)} (hS : IsEllipse S) (v : ℝ × ℝ) :
    IsEllipse ((fun p => (p.1 + v.1, p.2 + v.2)) '' S) := by
  obtain ⟨c, A, B, C, hA, hC, hdet, rfl⟩ := hS
  refine ⟨(c.1 + v.1, c.2 + v.2), A, B, C, hA, hC, hdet, ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hx : q.1 + v.1 - (c.1 + v.1) = q.1 - c.1 := by ring
    have hy : q.2 + v.2 - (c.2 + v.2) = q.2 - c.2 := by ring
    simpa [hx, hy] using hq
  · intro hp
    refine ⟨(p.1 - v.1, p.2 - v.2), ?_, ?_⟩
    · have hx : p.1 - v.1 - c.1 = p.1 - (c.1 + v.1) := by ring
      have hy : p.2 - v.2 - c.2 = p.2 - (c.2 + v.2) := by ring
      simpa [hx, hy] using hp
    · ext <;> ring

/-- Every ellipse is nonempty. -/
@[category test, AMS 37 52]
theorem isEllipse_nonempty {S : Set (ℝ × ℝ)} (hS : IsEllipse S) : S.Nonempty := by
  obtain ⟨c, A, B, C, hA, _, _, rfl⟩ := hS
  refine ⟨(c.1 + (Real.sqrt A)⁻¹, c.2), ?_⟩
  have hx : c.1 + (Real.sqrt A)⁻¹ - c.1 = (Real.sqrt A)⁻¹ := by ring
  simp [hx]
  rw [Real.sq_sqrt hA.le]
  field_simp [hA.ne']

/-- The empty set is not an ellipse. -/
@[category test, AMS 37 52]
theorem not_isEllipse_empty : ¬ IsEllipse (∅ : Set (ℝ × ℝ)) := by
  intro h
  exact Set.not_nonempty_empty (isEllipse_nonempty h)

/--
The Birkhoff–Poritsky conjecture. If the billiard map of a bounded strictly convex smooth planar
table is integrable near the boundary, then the boundary is an ellipse.
-/
@[category research open, AMS 37 52]
theorem birkhoff_billiard_conjecture (T : SmoothStrictlyConvexTable)
    (_hT : IsBirkhoffIntegrable T) : IsEllipse T.boundary := by
  sorry

end BirkhoffBilliardConjecture
