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
# The cabling conjecture

González-Acuña and Short conjectured that a nontrivial knot in $S^3$ has a reducible Dehn surgery
only when the knot is a cable knot and the surgery slope is the cabling slope. Cable surgery along
that slope is reducible. The conjecture is known for several families of knots, including torus
knots, satellite knots, and alternating knots, and remains open in general.

*References:*
* F. González-Acuña and H. Short, *Knot surgery and primeness*,
  Math. Proc. Cambridge Philos. Soc. **99** (1986), 89–102.
* R. Kirby, [*Problems in low-dimensional topology*](https://people.brandeis.edu/~ruberman/K2.pdf#page=59), Problem 1.79.
* L. Moser, *Elementary surgery along a torus knot*, Pacific J. Math. **38** (1971), 737–745.
-/

@[expose] public section

open Complex Topology
open scoped Manifold

namespace CablingConjecture

/-- Euclidean $4$-space. -/
abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-- Euclidean $3$-space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Euclidean plane. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- The $3$-sphere. -/
abbrev S3 := {x : R4 // ‖x‖ = 1}

/-- The $2$-sphere. -/
abbrev S2 := {x : R3 // ‖x‖ = 1}

/-- The circle, as the unit circle in the plane. -/
abbrev S1 := {x : R2 // ‖x‖ = 1}

/-- The closed unit disk. -/
abbrev D2 := {x : R2 // ‖x‖ ≤ 1}

/-- The closed unit $3$-ball. -/
abbrev B3 := {x : R3 // ‖x‖ ≤ 1}

/-- Identify the Euclidean unit circle with the complex unit circle. -/
noncomputable def toCircle (p : S1) : Circle :=
  ⟨⟨p.1 0, p.1 1⟩, by
    refine mem_sphere_zero_iff_norm.2 ?_
    have hnorm : ‖(⟨p.1 0, p.1 1⟩ : ℂ)‖ = ‖p.1‖ := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq]
      ring_nf
    simp [hnorm, p.2]⟩

/-- Identify the complex unit circle with the Euclidean unit circle. -/
noncomputable def ofCircle (z : Circle) : S1 :=
  ⟨WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im], by
    have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    have hnorm : ‖(WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im] : R2)‖ = ‖(z : ℂ)‖ := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq]
      ring_nf
    rw [hnorm, hz]⟩

@[category API, AMS 57]
lemma continuous_toCircle : Continuous toCircle := by
  refine Continuous.subtype_mk ?_ _
  have hre : Continuous fun p : S1 => p.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
  have him : Continuous fun p : S1 => p.1 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
  refine Continuous.congr ((Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul (continuous_const (y := Complex.I)))) ?_
  intro p
  apply Complex.ext <;> simp

@[category API, AMS 57]
lemma continuous_ofCircle : Continuous ofCircle := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi ?_
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact Complex.continuous_im.comp continuous_subtype_val

@[category API, AMS 57]
lemma ofCircle_toCircle (p : S1) : ofCircle (toCircle p) = p := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [ofCircle, toCircle]

@[category API, AMS 57]
lemma toCircle_ofCircle (z : Circle) : toCircle (ofCircle z) = z := by
  apply Circle.ext
  simp [ofCircle, toCircle]

/-- The Euclidean circle is homeomorphic to the complex unit circle. -/
noncomputable def circleHomeomorph : S1 ≃ₜ Circle where
  toFun := toCircle
  invFun := ofCircle
  left_inv := ofCircle_toCircle
  right_inv := toCircle_ofCircle
  continuous_toFun := continuous_toCircle
  continuous_invFun := continuous_ofCircle

/-- The boundary point of the disk in the direction of a circle point. -/
def diskBoundary (p : S1) : D2 :=
  ⟨p.1, le_of_eq p.2⟩

/-- A chart on a compact surface with boundary, with relatively open domain in `F` and
relatively open image in the closed half-plane `{u | 0 ≤ u 0}`. -/
structure SurfaceChart (F : Set S3) where
  source : Set S3
  source_subset : source ⊆ F
  source_open : ∃ U : Set S3, IsOpen U ∧ source = U ∩ F
  target : Set R2
  target_subset : target ⊆ {u : R2 | 0 ≤ u 0}
  target_open : ∃ V : Set R2, IsOpen V ∧ target = V ∩ {u : R2 | 0 ≤ u 0}
  toFun : S3 → R2
  invFun : R2 → S3
  mapsTo_toFun : Set.MapsTo toFun source target
  mapsTo_invFun : Set.MapsTo invFun target source
  continuous_toFun : ContinuousOn toFun source
  continuous_invFun : ContinuousOn invFun target
  left_inv : ∀ x ∈ source, invFun (toFun x) = x
  right_inv : ∀ u ∈ target, toFun (invFun u) = u

/-- A compact orientable embedded surface in the knot exterior whose boundary is the given
longitude. -/
def BoundsSeifertSurface (exterior : Set S3) (longitude : S1 → S3) : Prop :=
  ∃ F : Set S3, IsCompact F ∧ F ⊆ exterior ∧
    ∃ charts : List (SurfaceChart F),
      (∀ x ∈ F, ∃ c ∈ charts, x ∈ c.source) ∧
        (∀ c ∈ charts, ∀ d ∈ charts,
          ContDiffOn ℝ (⊤ : WithTop ℕ∞) (d.toFun ∘ c.invFun)
            (c.target ∩ c.invFun ⁻¹' d.source) ∧
          ∀ u ∈ c.target, c.invFun u ∈ d.source →
            0 < (fderiv ℝ (d.toFun ∘ c.invFun) u).det) ∧
        (∀ x ∈ F, (∃ θ, longitude θ = x) ↔
          ∃ c ∈ charts, x ∈ c.source ∧ (c.toFun x) 0 = 0) ∧
          ∀ θ, longitude θ ∈ F

/-- A framed knot in $S^3$: a smooth embedding of a solid torus whose core is the knot, with
meridian the disk boundary and Seifert longitude the core circle on the boundary torus. -/
structure FramedKnot where
  /-- Parametrization of a closed tubular neighborhood. -/
  tubular : S1 × D2 → S3
  embedding : IsEmbedding tubular
  /-- A smooth ambient extension of the tubular parametrization. -/
  ambient : R2 × R2 → R4
  ambient_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) ambient
  tubular_eq : ∀ (θ : S1) (u : D2), ((tubular (θ, u) : S3) : R4) = ambient (θ.1, u.1)
  /-- The tubular parametrization preserves orientation, in the coordinates
  (longitude, disk) of R2 x R2. This fixes the orientation of the meridian relative to the
  longitude, so that the signed cabling coefficient r of the cable curve is well defined:
  precomposing the tubular map with complex conjugation on the disk reverses orientation and is
  excluded. -/
  orientation_preserving : ∀ x : R2 × R2, ‖x.1‖ = 1 → ‖x.2‖ ≤ 1 →
    0 < ((LinearMap.toMatrix (Module.finBasis ℝ (R2 × R2))
      (Module.finBasis ℝ R4) (fderiv ℝ ambient x).toLinearMap).submatrix id
        (finCongr (by simp [Module.finrank_prod]))).det
  /-- The Seifert longitude bounds a compact embedded surface in the knot exterior. -/
  longitude_nullhomologous :
    BoundsSeifertSurface
      {x | ∀ θ : S1, ∀ u : D2, ‖(u : R2)‖ < 1 → tubular (θ, u) ≠ x}
      (fun θ => tubular (θ, diskBoundary (ofCircle 1)))

/-- The core circle of a framed knot. -/
def FramedKnot.core (K : FramedKnot) (θ : S1) : S3 :=
  K.tubular (θ, ⟨0, by simp⟩)

/-- The knot exterior, the complement of the open tubular neighborhood. -/
def knotExterior (K : FramedKnot) : Set S3 :=
  {x | ∀ θ : S1, ∀ u : D2, ‖(u : R2)‖ < 1 → K.tubular (θ, u) ≠ x}

/-- The exterior as a topological space. -/
abbrev KnotExterior (K : FramedKnot) := {x : S3 // x ∈ knotExterior K}

/-- A finite surgery slope `p/q` in lowest terms. -/
structure Slope where
  p : ℤ
  q : ℕ
  q_pos : 0 < q
  coprime : Nat.Coprime p.natAbs q

/-- Bézout coefficients completing a slope to an `SL(2, ℤ)` matrix with first column `(p, q)`. -/
noncomputable def slopeA (s : Slope) : ℤ :=
  -Int.gcdB s.p s.q

/-- The second Bézout coefficient for a slope. -/
noncomputable def slopeB (s : Slope) : ℤ :=
  Int.gcdA s.p s.q

/-- The torus homeomorphism in `(longitude, meridian)` coordinates sending the solid-torus
meridian `(ofCircle 1, z)` to the slope curve `s.p * μ + s.q * λ`. -/
noncomputable def dehnGluingMap (s : Slope) (x : S1 × S1) : S1 × S1 :=
  let lam := toCircle x.1
  let μ := toCircle x.2
  (ofCircle (lam ^ slopeB s * μ ^ (s.q : ℤ)), ofCircle (lam ^ slopeA s * μ ^ s.p))

/-- The inverse torus map in `(longitude, meridian)` coordinates. -/
noncomputable def dehnGluingMapInv (s : Slope) (x : S1 × S1) : S1 × S1 :=
  let lam := toCircle x.1
  let μ := toCircle x.2
  (ofCircle (lam ^ s.p * μ ^ (-(s.q : ℤ))),
    ofCircle (lam ^ (-slopeA s) * μ ^ slopeB s))

/-- The solid torus used for Dehn filling. -/
abbrev SolidTorus := S1 × D2

/-- Boundary inclusion of the solid torus. -/
def solidBoundary (x : S1 × S1) : SolidTorus :=
  (x.1, diskBoundary x.2)

/-- Boundary inclusion of the knot exterior, using the tubular framing. -/
def exteriorBoundary (K : FramedKnot) (x : S1 × S1) : KnotExterior K :=
  ⟨K.tubular (x.1, diskBoundary x.2), by
    intro θ u hu h
    have := K.embedding.injective h
    have hnorm : ‖((diskBoundary x.2 : D2) : R2)‖ = 1 := x.2.2
    have : (1 : ℝ) < 1 := by
      have := congrArg (fun p : S1 × D2 => ‖((p.2 : D2) : R2)‖) this
      simp [hnorm] at this
      linarith
    exact lt_irrefl _ this⟩

/-- The equivalence relation gluing the solid torus to the knot exterior along the slope. -/
def dehnRel (K : FramedKnot) (s : Slope) : Sum (KnotExterior K) SolidTorus →
    Sum (KnotExterior K) SolidTorus → Prop
  | .inl x, .inl y => x = y
  | .inr x, .inr y => x = y
  | .inl x, .inr y =>
      ∃ b : S1 × S1, x = exteriorBoundary K (dehnGluingMap s b) ∧ y = solidBoundary b
  | .inr y, .inl x =>
      ∃ b : S1 × S1, x = exteriorBoundary K (dehnGluingMap s b) ∧ y = solidBoundary b

/-- The Dehn surgery space, as a quotient of the exterior disjoint union the solid torus. -/
def dehnSurgery (K : FramedKnot) (s : Slope) : Type :=
  Quot (dehnRel K s)

instance (K : FramedKnot) (s : Slope) : TopologicalSpace (dehnSurgery K s) :=
  inferInstanceAs (TopologicalSpace (Quot (dehnRel K s)))

/-- A closed $3$-manifold is reducible when it contains a locally flat (bicollared) embedded
$2$-sphere that does not bound an embedded closed $3$-ball. -/
def IsReducible (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ b : S2 × Set.Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding b ∧
    ¬ ∃ g : B3 → M, IsEmbedding g ∧
      g '' {x : B3 | ‖(x : R3)‖ = 1} = Set.range (fun p : S2 => b (p, ⟨0, by norm_num⟩))

/-- An ambient isotopy of `S^3` carrying one knot to another. -/
def AmbientIsotopic (K L : S1 → S3) : Prop :=
  ∃ H : ℝ → S3 ≃ₜ S3,
    H 0 = Homeomorph.refl S3 ∧
      (∀ θ, H 1 (K θ) = L θ) ∧
        Continuous fun p : ℝ × S3 => H p.1 p.2

/-- The `(r, s)`-curve on the boundary of the tubular neighborhood of `C`, in the convention
`r μ + s λ`. -/
noncomputable def cableCurve (C : FramedKnot) (r : ℤ) (s : ℕ) (t : S1) : S3 :=
  let z := toCircle t
  C.tubular (ofCircle (z ^ s), diskBoundary (ofCircle (z ^ r)))

/-- `K` is an `(r, s)`-cable knot. -/
def IsCableKnot (K : FramedKnot) (r : ℤ) (s : ℕ) : Prop :=
  2 ≤ s ∧ Nat.Coprime r.natAbs s ∧
    ∃ C : FramedKnot, AmbientIsotopic K.core (cableCurve C r s)

/-- The unknot, realized as the unit circle in the first two coordinates of `S^3`. -/
def unknotCore (θ : S1) : S3 :=
  ⟨WithLp.toLp 2 ![θ.1 0, θ.1 1, 0, 0], by
    have h : ‖(WithLp.toLp 2 ![θ.1 0, θ.1 1, 0, 0] : R4)‖ = ‖θ.1‖ := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [h, θ.2]⟩

/-- A framed knot is the unknot when its core is ambient isotopic to the standard unknot. -/
def IsUnknot (K : FramedKnot) : Prop :=
  AmbientIsotopic K.core unknotCore

/--
**The cabling conjecture.**

If a nontrivial knot has a reducible Dehn surgery, then the knot is a cable knot and the surgery
slope is the cabling slope.
-/
@[category research open, AMS 57]
theorem cabling_conjecture (K : FramedKnot) (hK : ¬ IsUnknot K) (s : Slope)
    (hred : IsReducible (dehnSurgery K s)) :
    ∃ (r : ℤ) (t : ℕ), IsCableKnot K r t ∧ s.q = 1 ∧ s.p = r * t := by
  sorry

/-- Every coprime slope satisfies Bézout's identity. -/
@[category test, AMS 57]
theorem slope_bezout (s : Slope) : ∃ a b : ℤ, s.p * b - s.q * a = 1 := by
  refine ⟨slopeA s, slopeB s, ?_⟩
  have hgcd : (Int.gcd s.p s.q : ℤ) = 1 := by
    have : Nat.gcd s.p.natAbs s.q = 1 := s.coprime.gcd_eq_one
    simpa [Int.gcd] using congrArg (fun n : ℕ => (n : ℤ)) this
  have hb := Int.gcd_eq_gcd_ab s.p s.q
  simp [slopeA, slopeB]
  linarith

/-- Under `dehnGluingMap`, the filling meridian `(ofCircle 1, z)` maps to
`s.q * λ + s.p * μ` in `(longitude, meridian)` coordinates. -/
@[category test, AMS 57]
theorem dehnGluingMap_filling_meridian (s : Slope) (z : S1) :
    dehnGluingMap s (ofCircle 1, z) =
      (ofCircle (toCircle z ^ (s.q : ℤ)), ofCircle (toCircle z ^ s.p)) := by
  simp [dehnGluingMap, toCircle_ofCircle]

/-- The boundary gluing map of a slope is a homeomorphism of the torus. -/
@[category test, AMS 57]
noncomputable def dehnGluingMap_homeomorph (s : Slope) : (S1 × S1) ≃ₜ (S1 × S1) where
  toFun := dehnGluingMap s
  invFun := dehnGluingMapInv s
  left_inv := by
    intro x
    have hbez : s.p * slopeB s - (s.q : ℤ) * slopeA s = 1 := by
      have hgcd : (Int.gcd s.p s.q : ℤ) = 1 := by
        have : Nat.gcd s.p.natAbs s.q = 1 := s.coprime.gcd_eq_one
        simpa [Int.gcd] using congrArg (fun n : ℕ => (n : ℤ)) this
      have hb := Int.gcd_eq_gcd_ab s.p s.q
      simp [slopeA, slopeB]
      linarith
    rcases x with ⟨lam, μ⟩
    apply Prod.ext <;> apply Subtype.ext
    · simp only [dehnGluingMap, dehnGluingMapInv, toCircle_ofCircle]
      have hpow :
          (toCircle lam ^ slopeB s * toCircle μ ^ (s.q : ℤ)) ^ s.p *
            (toCircle lam ^ slopeA s * toCircle μ ^ s.p) ^ (-(s.q : ℤ)) =
            toCircle lam := by
        rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
        calc
          toCircle lam ^ (slopeB s * s.p) * toCircle μ ^ ((s.q : ℤ) * s.p) *
              (toCircle lam ^ (slopeA s * -(s.q : ℤ)) * toCircle μ ^ (s.p * -(s.q : ℤ)))
            = (toCircle lam ^ (slopeB s * s.p) * toCircle lam ^ (slopeA s * -(s.q : ℤ))) *
              (toCircle μ ^ ((s.q : ℤ) * s.p) * toCircle μ ^ (s.p * -(s.q : ℤ))) := mul_mul_mul_comm _ _ _ _
          _ = toCircle lam ^ (slopeB s * s.p + slopeA s * -(s.q : ℤ)) *
              toCircle μ ^ ((s.q : ℤ) * s.p + s.p * -(s.q : ℤ)) := by rw [← zpow_add, ← zpow_add]
          _ = toCircle lam ^ (1 : ℤ) * toCircle μ ^ (0 : ℤ) := by
              congr 2 <;> linarith
          _ = toCircle lam := by simp
      simpa [ofCircle_toCircle] using congrArg (fun z => (ofCircle z).1) hpow
    · simp only [dehnGluingMap, dehnGluingMapInv, toCircle_ofCircle]
      have hpow :
          (toCircle lam ^ slopeB s * toCircle μ ^ (s.q : ℤ)) ^ (-slopeA s) *
            (toCircle lam ^ slopeA s * toCircle μ ^ s.p) ^ slopeB s =
            toCircle μ := by
        rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
        calc
          toCircle lam ^ (slopeB s * -slopeA s) * toCircle μ ^ ((s.q : ℤ) * -slopeA s) *
              (toCircle lam ^ (slopeA s * slopeB s) * toCircle μ ^ (s.p * slopeB s))
            = (toCircle lam ^ (slopeB s * -slopeA s) * toCircle lam ^ (slopeA s * slopeB s)) *
              (toCircle μ ^ ((s.q : ℤ) * -slopeA s) * toCircle μ ^ (s.p * slopeB s)) := mul_mul_mul_comm _ _ _ _
          _ = toCircle lam ^ (slopeB s * -slopeA s + slopeA s * slopeB s) *
              toCircle μ ^ ((s.q : ℤ) * -slopeA s + s.p * slopeB s) := by rw [← zpow_add, ← zpow_add]
          _ = toCircle lam ^ (0 : ℤ) * toCircle μ ^ (1 : ℤ) := by
              congr 2 <;> linarith
          _ = toCircle μ := by simp
      simpa [ofCircle_toCircle] using congrArg (fun z => (ofCircle z).1) hpow
  right_inv := by
    intro x
    have hbez : s.p * slopeB s - (s.q : ℤ) * slopeA s = 1 := by
      have hgcd : (Int.gcd s.p s.q : ℤ) = 1 := by
        have : Nat.gcd s.p.natAbs s.q = 1 := s.coprime.gcd_eq_one
        simpa [Int.gcd] using congrArg (fun n : ℕ => (n : ℤ)) this
      have hb := Int.gcd_eq_gcd_ab s.p s.q
      simp [slopeA, slopeB]
      linarith
    rcases x with ⟨lam, μ⟩
    apply Prod.ext <;> apply Subtype.ext
    · simp only [dehnGluingMap, dehnGluingMapInv, toCircle_ofCircle]
      have hpow :
          (toCircle lam ^ s.p * toCircle μ ^ (-(s.q : ℤ))) ^ slopeB s *
            (toCircle lam ^ (-slopeA s) * toCircle μ ^ slopeB s) ^ (s.q : ℤ) =
            toCircle lam := by
        rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
        calc
          toCircle lam ^ (s.p * slopeB s) * toCircle μ ^ (-(s.q : ℤ) * slopeB s) *
              (toCircle lam ^ (-slopeA s * (s.q : ℤ)) * toCircle μ ^ (slopeB s * (s.q : ℤ)))
            = (toCircle lam ^ (s.p * slopeB s) * toCircle lam ^ (-slopeA s * (s.q : ℤ))) *
              (toCircle μ ^ (-(s.q : ℤ) * slopeB s) * toCircle μ ^ (slopeB s * (s.q : ℤ))) := mul_mul_mul_comm _ _ _ _
          _ = toCircle lam ^ (s.p * slopeB s + -slopeA s * (s.q : ℤ)) *
              toCircle μ ^ (-(s.q : ℤ) * slopeB s + slopeB s * (s.q : ℤ)) := by rw [← zpow_add, ← zpow_add]
          _ = toCircle lam ^ (1 : ℤ) * toCircle μ ^ (0 : ℤ) := by
              congr 2 <;> linarith
          _ = toCircle lam := by simp
      simpa [ofCircle_toCircle] using congrArg (fun z => (ofCircle z).1) hpow
    · simp only [dehnGluingMap, dehnGluingMapInv, toCircle_ofCircle]
      have hpow :
          (toCircle lam ^ s.p * toCircle μ ^ (-(s.q : ℤ))) ^ slopeA s *
            (toCircle lam ^ (-slopeA s) * toCircle μ ^ slopeB s) ^ s.p =
            toCircle μ := by
        rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
        calc
          toCircle lam ^ (s.p * slopeA s) * toCircle μ ^ (-(s.q : ℤ) * slopeA s) *
              (toCircle lam ^ (-slopeA s * s.p) * toCircle μ ^ (slopeB s * s.p))
            = (toCircle lam ^ (s.p * slopeA s) * toCircle lam ^ (-slopeA s * s.p)) *
              (toCircle μ ^ (-(s.q : ℤ) * slopeA s) * toCircle μ ^ (slopeB s * s.p)) := mul_mul_mul_comm _ _ _ _
          _ = toCircle lam ^ (s.p * slopeA s + -slopeA s * s.p) *
              toCircle μ ^ (-(s.q : ℤ) * slopeA s + slopeB s * s.p) := by rw [← zpow_add, ← zpow_add]
          _ = toCircle lam ^ (0 : ℤ) * toCircle μ ^ (1 : ℤ) := by
              congr 2 <;> linarith
          _ = toCircle μ := by simp
      simpa [ofCircle_toCircle] using congrArg (fun z => (ofCircle z).1) hpow
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_ <;>
      exact continuous_ofCircle.comp <|
        ((continuous_zpow _).comp (continuous_toCircle.comp continuous_fst)).mul
          ((continuous_zpow _).comp (continuous_toCircle.comp continuous_snd))
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_ <;>
      exact continuous_ofCircle.comp <|
        ((continuous_zpow _).comp (continuous_toCircle.comp continuous_fst)).mul
          ((continuous_zpow _).comp (continuous_toCircle.comp continuous_snd))

/-- Ambient isotopy is reflexive. -/
@[category test, AMS 57]
theorem ambientIsotopy_refl (K : S1 → S3) : AmbientIsotopic K K := by
  refine ⟨fun _ => Homeomorph.refl S3, rfl, fun _ => rfl, ?_⟩
  exact continuous_snd

/-- Ambient isotopy is symmetric. -/
@[category test, AMS 57]
theorem ambientIsotopy_symm {K L : S1 → S3} (h : AmbientIsotopic K L) : AmbientIsotopic L K := by
  obtain ⟨H, h0, h1, hcont⟩ := h
  refine ⟨fun t => (H (1 - t)).trans (H 1).symm, ?_, ?_, ?_⟩
  · ext x
    simp
  · intro θ
    simp [Homeomorph.trans_apply, ← h1 θ, h0]
  · have hH : Continuous fun p : ℝ × S3 => H (1 - p.1) p.2 :=
      hcont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
    exact (H 1).symm.continuous.comp hH

/-- Reducibility is invariant under homeomorphism. -/
@[category test, AMS 57]
theorem isReducible_of_homeomorph {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) : IsReducible M ↔ IsReducible N := by
  constructor
  · rintro ⟨b, hb, hball⟩
    refine ⟨e ∘ b, e.isOpenEmbedding.comp hb, ?_⟩
    rintro ⟨g, hg, hgb⟩
    apply hball
    refine ⟨e.symm ∘ g, e.symm.isEmbedding.comp hg, ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : e (e.symm (g y)) ∈ Set.range (fun p : S2 => (e ∘ b) (p, ⟨0, by norm_num⟩)) := by
        rw [← hgb]
        exact ⟨y, hy, by simp⟩
      rcases this with ⟨z, hz⟩
      exact ⟨z, e.injective (by simpa using hz)⟩
    · rintro ⟨z, rfl⟩
      have : e (b (z, ⟨0, by norm_num⟩)) ∈ g '' {y : B3 | ‖(y : R3)‖ = 1} := by
        rw [hgb]
        exact ⟨z, rfl⟩
      rcases this with ⟨y, hy, hgy⟩
      refine ⟨y, hy, ?_⟩
      apply e.injective
      simpa using hgy
  · rintro ⟨b, hb, hball⟩
    refine ⟨e.symm ∘ b, e.symm.isOpenEmbedding.comp hb, ?_⟩
    rintro ⟨g, hg, hgb⟩
    apply hball
    refine ⟨e ∘ g, e.isEmbedding.comp hg, ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : e.symm (e (g y)) ∈ Set.range (fun p : S2 => (e.symm ∘ b) (p, ⟨0, by norm_num⟩)) := by
        rw [← hgb]
        exact ⟨y, hy, by simp⟩
      rcases this with ⟨z, hz⟩
      exact ⟨z, e.symm.injective (by simpa using hz)⟩
    · rintro ⟨z, rfl⟩
      have : e.symm (b (z, ⟨0, by norm_num⟩)) ∈ g '' {y : B3 | ‖(y : R3)‖ = 1} := by
        rw [hgb]
        exact ⟨z, rfl⟩
      rcases this with ⟨y, hy, hgy⟩
      refine ⟨y, hy, ?_⟩
      apply e.symm.injective
      simpa using hgy

/-- The cabling slope of an `(r, s)`-cable is the integral slope `rs`. -/
@[category test, AMS 57]
theorem cablingSlope_isCoprime (r : ℤ) (s : ℕ) :
    Nat.Coprime (r * s).natAbs 1 ∧ 0 < (1 : ℕ) := by
  exact ⟨Nat.coprime_one_right _, by omega⟩

end CablingConjecture
