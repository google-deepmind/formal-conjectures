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
# The McMullen problem

The *McMullen problem*, communicated by Peter McMullen to David Larman, asks: what is the largest
number $\nu(d)$ such that any $\nu(d)$ points in general position in $\mathbb{R}^d$ can be mapped
into convex position by a projective transformation?

Larman (1972) proved $2d + 1 \leq \nu(d) \leq (d + 1)^2$. The upper bound was improved by
Las Vergnas (1986) to $\nu(d) \leq (d + 1)(d + 2) / 2$ and by Ramírez Alfonsín (2001) to
$\nu(d) \leq 2d + \lceil (d + 1) / 2 \rceil$. It is conjectured that $\nu(d) = 2d + 1$, which is
known for $d = 2, 3, 4$.

A *projective transformation* of $\mathbb{R}^d$ is given in homogeneous coordinates by an
invertible $(d + 1) \times (d + 1)$ matrix $M$: the point $x$ is sent to the point whose
homogeneous coordinates are $M (x, 1)$, provided the last coordinate of $M (x, 1)$ is nonzero.

*References:*
- [Wikipedia: McMullen problem](https://en.wikipedia.org/wiki/McMullen_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [La72] D. G. Larman, *On sets projectively equivalent to the vertices of a convex polytope*,
  Bull. London Math. Soc. 4 (1972), 6–12.
- [RA01] J. L. Ramírez Alfonsín, *Lawrence oriented matroids and a problem of McMullen on
  projective equivalences of polytopes*, European J. Combin. 22 (2001), 723–731.
- [FLS01] D. Forge, M. Las Vergnas and P. Schuchert, *10 points in dimension 4 not projectively
  equivalent to the vertices of a convex polytope*, European J. Combin. 22 (2001), 705–708.
-/

@[expose] public section

open scoped Matrix

namespace McMullenProblem

/-- A finite set `X` of points of $\mathbb{R}^d$ is in *general position* if every subset of at
most $d + 1$ points is affinely independent. -/
def InGeneralPosition {d : ℕ} (X : Finset (Fin d → ℝ)) : Prop :=
  ∀ Y ⊆ X, Y.card ≤ d + 1 → AffineIndependent ℝ ((↑) : ↥Y → Fin d → ℝ)

/-- A finite set `X` of points is in *convex position* if no point of `X` lies in the convex hull
of the others, i.e. the points of `X` are the vertices of a convex polytope. -/
def InConvexPosition {d : ℕ} (X : Finset (Fin d → ℝ)) : Prop :=
  ConvexIndependent ℝ ((↑) : ↥X → Fin d → ℝ)

/-- The homogeneous coordinate vector $(x, 1)$ of a point $x \in \mathbb{R}^d$. -/
def homogenize {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc x 1

/-- The image of the homogeneous vector of `x` under the matrix `M`. -/
def homImage {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (x : Fin d → ℝ) :
    Fin (d + 1) → ℝ :=
  M *ᵥ homogenize x

/-- The projective transformation given by `M` is defined at `x` if the last homogeneous
coordinate of `M (x, 1)` is nonzero, i.e. the image of `x` is not at infinity. -/
def IsDefinedAt {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (x : Fin d → ℝ) : Prop :=
  homImage M x (Fin.last d) ≠ 0

/-- The image of `x` under the projective transformation given by `M`. -/
noncomputable def projMap {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i => homImage M x i.castSucc / homImage M x (Fin.last d)

/-- `X` can be mapped into convex position by a projective transformation. -/
def MapsToConvexPosition {d : ℕ} (X : Finset (Fin d → ℝ)) : Prop :=
  ∃ M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, M.det ≠ 0 ∧ (∀ x ∈ X, IsDefinedAt M x) ∧
    InConvexPosition (X.image (projMap M))

/-- `n` is *admissible* in dimension `d` if every set of `n` points in general position in
$\mathbb{R}^d$ can be mapped into convex position by a projective transformation. -/
def Admissible (d n : ℕ) : Prop :=
  ∀ X : Finset (Fin d → ℝ), X.card = n → InGeneralPosition X → MapsToConvexPosition X

/-- $\nu(d)$, the largest number of points in general position in $\mathbb{R}^d$ that can always
be mapped into convex position by a projective transformation. It is taken in `WithTop ℕ`, so
that the value is `⊤` if there were arbitrarily large admissible `n`. -/
noncomputable def nu (d : ℕ) : WithTop ℕ :=
  sSup ((fun n : ℕ => (n : WithTop ℕ)) '' {n : ℕ | Admissible d n})

/-- The conjectured answer to the McMullen problem: $\nu(d) = 2d + 1$. -/
def mcmullen_problem.answer (d : ℕ) : ℕ := 2 * d + 1

/--
**The McMullen problem.** Determine the largest number $\nu(d)$ such that any $\nu(d)$ points in
general position in $\mathbb{R}^d$ can be mapped into convex position by a projective
transformation.
-/
@[category research open, question value, AMS 51 52]
theorem mcmullen_problem (d : ℕ) (hd : 1 ≤ d) : nu d = mcmullen_problem.answer d := by
  sorry

/--
**McMullen's conjecture.** $\nu(d) = 2d + 1$ for every $d \geq 1$. This is known for
$d = 2, 3, 4$ [La72, FLS01].
-/
@[category research open, AMS 51 52]
theorem mcmullen_conjecture (d : ℕ) (hd : 1 ≤ d) : nu d = 2 * d + 1 := by
  sorry

/-! ### Sanity checks -/

@[category API, AMS 51 52]
def pt (x y : ℝ) : Fin 2 → ℝ := ![x, y]

@[category API, AMS 51 52]
theorem notMem_convexHull_of_linear {d : ℕ} (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x : Fin d → ℝ)
    (s : Set (Fin d → ℝ)) (h : ∀ y ∈ s, f y < f x) : x ∉ convexHull ℝ s := by
  intro hx
  have hsub : convexHull ℝ s ⊆ {y | f y < f x} :=
    convexHull_min (fun y hy => h y hy) (convex_halfSpace_lt (f.isLinear) _)
  have : f x < f x := hsub hx
  exact lt_irrefl _ this

@[category API, AMS 51 52]
theorem inConvex_of_forall {d : ℕ} {X : Finset (Fin d → ℝ)}
    (h : ∀ x ∈ X, ∃ f : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ y ∈ X, y ≠ x → f y < f x) :
    ConvexIndependent ℝ ((↑) : ↥X → Fin d → ℝ) := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hi
  obtain ⟨f, hf⟩ := h i i.2
  refine notMem_convexHull_of_linear f (↑i) _ ?_ hi
  intro y hy
  rw [Set.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hz' : z ∈ s ∧ z ≠ i := hz
  exact hf z z.2 (fun e => hz'.2 (Subtype.ext e))

@[category API, AMS 51 52]
def coord (i : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i

@[category test, AMS 51 52]
noncomputable def unitSquare : Finset (Fin 2 → ℝ) := {pt 0 0, pt 1 0, pt 1 1, pt 0 1}

@[category test, AMS 51 52]
theorem unitSquare_convex : ConvexIndependent ℝ ((↑) : ↥unitSquare → Fin 2 → ℝ) := by
  apply inConvex_of_forall
  intro x hx
  simp only [unitSquare, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · refine ⟨-(coord 0 + coord 1), ?_⟩
    intro y hy hne
    simp only [unitSquare, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp_all [coord, pt]
  · refine ⟨coord 0 - coord 1, ?_⟩
    intro y hy hne
    simp only [unitSquare, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp_all [coord, pt]
  · refine ⟨coord 0 + coord 1, ?_⟩
    intro y hy hne
    simp only [unitSquare, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp_all [coord, pt]
  · refine ⟨coord 1 - coord 0, ?_⟩
    intro y hy hne
    simp only [unitSquare, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp_all [coord, pt]


@[category API, AMS 51 52]
theorem combo_mem_convexHull {d : ℕ} {s : Set (Fin d → ℝ)} {x y : Fin d → ℝ}
    (hx : x ∈ s) (hy : y ∈ s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ convexHull ℝ s :=
  segment_subset_convexHull hx hy ⟨a, b, ha, hb, hab, rfl⟩

@[category test, AMS 51 52]
theorem centroid_mem : pt 1 1 ∈ convexHull ℝ ({pt 0 0, pt 3 0, pt 0 3} : Set (Fin 2 → ℝ)) := by
  have hB : pt 3 0 ∈ ({pt 0 0, pt 3 0, pt 0 3} : Set (Fin 2 → ℝ)) := by simp
  have hC : pt 0 3 ∈ ({pt 0 0, pt 3 0, pt 0 3} : Set (Fin 2 → ℝ)) := by simp
  have hA : pt 0 0 ∈ ({pt 0 0, pt 3 0, pt 0 3} : Set (Fin 2 → ℝ)) := by simp
  have hm : (1 / 2 : ℝ) • pt 3 0 + (1 / 2 : ℝ) • pt 0 3 ∈
      convexHull ℝ ({pt 0 0, pt 3 0, pt 0 3} : Set (Fin 2 → ℝ)) :=
    combo_mem_convexHull hB hC (by norm_num) (by norm_num) (by norm_num)
  have hA' : pt 0 0 ∈ convexHull ℝ ({pt 0 0, pt 3 0, pt 0 3} : Set (Fin 2 → ℝ)) :=
    subset_convexHull ℝ _ hA
  have := combo_mem_convexHull (s := convexHull ℝ ({pt 0 0, pt 3 0, pt 0 3} : Set (Fin 2 → ℝ)))
    hA' hm (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
  rw [convexHull_eq_self.2 (convex_convexHull ℝ _)] at this
  convert this using 1
  funext j
  fin_cases j <;> simp [pt] <;> norm_num

@[category test, AMS 51 52]
noncomputable def triangleWithInterior : Finset (Fin 2 → ℝ) := {pt 0 0, pt 3 0, pt 0 3, pt 1 1}

@[category test, AMS 51 52]
theorem triangleWithInterior_not_convex :
    ¬ ConvexIndependent ℝ ((↑) : ↥triangleWithInterior → Fin 2 → ℝ) := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro h
  have hmem : pt 1 1 ∈ triangleWithInterior := by simp [triangleWithInterior]
  have := h ⟨pt 1 1, hmem⟩ Set.univ
  apply this
  have hset : (Subtype.val '' (Set.univ \ {(⟨pt 1 1, hmem⟩ : ↥triangleWithInterior)}) :
      Set (Fin 2 → ℝ)) = {pt 0 0, pt 3 0, pt 0 3} := by
    ext y
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' := z.2
      simp only [triangleWithInterior, Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with h1 | h1 | h1 | h1
      · simp [h1]
      · simp [h1]
      · simp [h1]
      · exact absurd (Subtype.ext h1) hz
    · intro hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨⟨pt 0 0, by simp [triangleWithInterior]⟩, by
          intro e; have := congrArg Subtype.val e; simp [pt, funext_iff, Fin.forall_fin_two] at this, rfl⟩
      · exact ⟨⟨pt 3 0, by simp [triangleWithInterior]⟩, by
          intro e; have := congrArg Subtype.val e; simp [pt, funext_iff, Fin.forall_fin_two] at this, rfl⟩
      · exact ⟨⟨pt 0 3, by simp [triangleWithInterior]⟩, by
          intro e; have := congrArg Subtype.val e; simp [pt, funext_iff, Fin.forall_fin_two] at this, rfl⟩
  rw [hset]
  exact centroid_mem

@[category test, AMS 51 52]
def toSquare : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 1, 0; 0, 1, 0; -2, 0, 3]

@[category test, AMS 51 52]
theorem toSquare_maps :
    projMap toSquare (pt 0 0) = pt 0 0 ∧ projMap toSquare (pt 3 0) = pt 1 0 ∧
    projMap toSquare (pt 0 3) = pt 1 1 ∧ projMap toSquare (pt 1 1) = pt 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · funext i
    fin_cases i <;>
    · simp [projMap, homImage, homogenize, toSquare, pt, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fin.snoc]
      try norm_num

@[category test, AMS 51 52]
theorem image_eq : triangleWithInterior.image (projMap toSquare) = unitSquare := by
  obtain ⟨h1, h2, h3, h4⟩ := toSquare_maps
  ext y
  simp only [triangleWithInterior, unitSquare, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp [h4]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨pt 0 0, by simp, h1⟩
    · exact ⟨pt 3 0, by simp, h2⟩
    · exact ⟨pt 0 3, by simp, h3⟩
    · exact ⟨pt 1 1, by simp, h4⟩

@[category test, AMS 51 52]
theorem defined : ∀ x ∈ triangleWithInterior, homImage toSquare x (Fin.last 2) ≠ 0 := by
  intro x hx
  simp only [triangleWithInterior, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp [homImage, homogenize, toSquare, pt, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.snoc] <;> try norm_num

@[category test, AMS 51 52]
theorem det_ne : toSquare.det ≠ 0 := by
  rw [Matrix.det_fin_three]; simp [toSquare]

/-- The triangle with an interior point is mapped to the unit square, which is in convex
position, so it can be mapped into convex position by a projective transformation. -/
@[category test, AMS 51 52]
theorem triangleWithInterior_mapsToConvexPosition : MapsToConvexPosition triangleWithInterior := by
  refine ⟨toSquare, det_ne, defined, ?_⟩
  rw [image_eq]
  exact unitSquare_convex

/-- The identity matrix gives the identity projective transformation. -/
@[category test, AMS 51 52]
theorem projMap_one {d : ℕ} (x : Fin d → ℝ) :
    projMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) x = x := by
  funext i
  simp [projMap, homImage, homogenize]

end McMullenProblem
