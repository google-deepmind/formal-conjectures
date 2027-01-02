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
# Unbounded orbits for polygonal outer billiards

Let $P$ be a convex polygon in the plane. The *outer billiard map* $T$ about $P$ is defined for a
point $x$ outside $P$ as follows: there are two support lines from $x$ to $P$; choose the one such
that $P$ lies to the right of the directed line from $x$ to the point of tangency $w$ (a vertex of
$P$, for $x$ outside a set of measure zero), and let $T(x)$ be the reflection $2w - x$ of $x$
through $w$.

All orbits are bounded when $P$ is a rational polygon (Vivaldi–Shaidenko) or a regular polygon.
Schwartz (2007) settled the existence question by showing that the outer billiard about the
Penrose kite, an irrational (but not quasirational) quadrilateral, has unbounded orbits.
Dolgopyat–Fayad constructed unbounded orbits for the semidisk, which has a straight edge and
corners.

The conjecture formalized here asserts that for every $n \ge 4$, for
Lebesgue-almost every convex $n$-gon, the outer billiard has an unbounded orbit. We parametrize
$n$-gons by $n$-tuples of points of the plane $\mathbb{R}^2$.

*References:*
- [Wikipedia, Outer billiard](https://en.wikipedia.org/wiki/Outer_billiard)
- R. Schwartz, *Unbounded orbits for outer billiards I*, J. Mod. Dyn. **1** (2007), 371–424.
- F. Vivaldi, A. Shaidenko, *Global stability of a class of discontinuous dual billiards*,
  Comm. Math. Phys. **110** (1987), 625–640.
- D. Dolgopyat, B. Fayad, *Unbounded orbits for semicircular outer billiard*,
  Ann. Henri Poincaré **10** (2009), 357–375, https://math.umd.edu/~dolgop/outer13.pdf.
-/

@[expose] public section

open Set EuclideanGeometry MeasureTheory

namespace OuterBilliards

/-- The determinant `a₀ b₁ - a₁ b₀` of two plane vectors. It is positive when `b` lies to the
left of the directed line in the direction `a`. -/
def det2 (a b : ℝ²) : ℝ := a 0 * b 1 - a 1 * b 0

/-- The vertex set of the tuple `v`. -/
def vertexSet {n : ℕ} (v : Fin n → ℝ²) : Set ℝ² := Set.range v

/-- The tuple `v` lists the vertices of a convex `n`-gon: the vertices are pairwise distinct and
each of them is an extreme point of their convex hull. -/
def IsConvexNGon {n : ℕ} (v : Fin n → ℝ²) : Prop :=
  Function.Injective v ∧
    ∀ i, v i ∉ convexHull ℝ (vertexSet v \ {v i})

/-- `w` is a vertex of the polygon with vertex set `V` that is *seen from the right* from `x`:
the line through `x` and `w` meets the polygon only at `w`, and all other vertices lie strictly to
the right of the directed line from `x` through `w`. -/
def IsRightSupportVertex (V : Set ℝ²) (x w : ℝ²) : Prop :=
  w ∈ V ∧ ∀ u ∈ V, u ≠ w → det2 (w - x) (u - x) < 0

/-- `y` is the image of `x` under the outer billiard map about the polygon with vertex set `V`:
`y` is the reflection `2w - x` of `x` through a vertex `w` seen from the right from `x`. -/
def OuterStep (V : Set ℝ²) (x y : ℝ²) : Prop :=
  ∃ w, IsRightSupportVertex V x w ∧ y = (2 : ℝ) • w - x

/-- The outer billiard about the polygon with vertex set `V` has an *unbounded orbit*: there is a
bi-infinite sequence of points, each mapped to the next by the outer billiard map, whose range is
unbounded. -/
def HasUnboundedOrbit (V : Set ℝ²) : Prop :=
  ∃ x : ℤ → ℝ², (∀ k, OuterStep V (x k) (x (k + 1))) ∧ ¬ Bornology.IsBounded (Set.range x)

/--
**Unbounded orbits for almost every polygonal outer billiard.**
For every `n ≥ 4`, for Lebesgue-almost every `n`-tuple of points of the plane that forms the
vertex set of a convex `n`-gon, the outer billiard about that polygon has an unbounded orbit.
-/
@[category research open, AMS 37 52]
theorem outer_billiards_almost_every_polygon_unbounded_orbit (n : ℕ) (hn : 4 ≤ n) :
    ∀ᵐ v : Fin n → ℝ², IsConvexNGon v → HasUnboundedOrbit (vertexSet v) := by
  sorry

/-! ### Sanity checks -/

/-- Sanity check: the determinant is alternating. -/
@[category test, AMS 37 52]
theorem det2_self (a : ℝ²) : det2 a a = 0 := by
  simp [det2]; ring

/-- Sanity check: swapping the arguments changes the sign of the determinant. -/
@[category test, AMS 37 52]
theorem det2_swap (a b : ℝ²) : det2 b a = - det2 a b := by
  simp [det2]; ring

/-- Sanity check: reflecting a point through `w` twice gives back the point. -/
@[category test, AMS 37 52]
theorem reflect_reflect (w x : ℝ²) : (2 : ℝ) • w - ((2 : ℝ) • w - x) = x := by
  abel

/-- The vertices `(0,0)`, `(1,0)`, `(1,1)`, `(0,1)` of the unit square, cyclically ordered. -/
def square : Fin 4 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

@[category API, AMS 37 52]
lemma sq0 : square 0 = !₂[0, 0] := rfl
@[category API, AMS 37 52]
lemma sq1 : square 1 = !₂[1, 0] := rfl
@[category API, AMS 37 52]
lemma sq2 : square 2 = !₂[1, 1] := rfl
@[category API, AMS 37 52]
lemma sq3 : square 3 = !₂[0, 1] := rfl

/-- If every point of `s` satisfies the linear inequality `c ≤ a x₀ + b x₁`, then so does every
point of its convex hull. -/
@[category API, AMS 37 52]
lemma convexHull_halfplane {s : Set ℝ²} {a b c : ℝ} (h : ∀ u ∈ s, c ≤ a * u 0 + b * u 1) :
    ∀ u ∈ convexHull ℝ s, c ≤ a * u 0 + b * u 1 := by
  have hconv : Convex ℝ {u : ℝ² | c ≤ a * u 0 + b * u 1} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have e0 : (s • x + t • y) 0 = s * x 0 + t * y 0 := by simp
    have e1 : (s • x + t • y) 1 = s * x 1 + t * y 1 := by simp
    rw [e0, e1]
    have hc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]
  exact convexHull_min (fun u hu => h u hu) hconv

@[category API, AMS 37 52]
lemma square_mem (u : ℝ²) (hu : u ∈ vertexSet square) :
    u = square 0 ∨ u = square 1 ∨ u = square 2 ∨ u = square 3 := by
  obtain ⟨i, rfl⟩ := hu
  fin_cases i <;> simp

/-- Sanity check: the unit square is a convex `4`-gon. -/
@[category test, AMS 37 52]
theorem isConvexNGon_square : IsConvexNGon square := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso
         have h0 := congrArg (fun p : ℝ² => p 0) h
         have h1 := congrArg (fun p : ℝ² => p 1) h
         simp [square] at h0 h1)
  · intro i hi
    fin_cases i
    · have := convexHull_halfplane (s := vertexSet square \ {square 0}) (a := 1) (b := 1) (c := 1) ?_ _ hi
      · simp [sq0] at this; linarith
      · rintro u ⟨hu, hne⟩
        rcases square_mem u hu with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · simp [sq1]
        · simp [sq2]
        · simp [sq3]
    · have := convexHull_halfplane (s := vertexSet square \ {square 1}) (a := -1) (b := 1) (c := 0) ?_ _ hi
      · simp [sq1] at this; linarith
      · rintro u ⟨hu, hne⟩
        rcases square_mem u hu with rfl | rfl | rfl | rfl
        · simp [sq0]
        · exact absurd rfl hne
        · simp [sq2]
        · simp [sq3]
    · have := convexHull_halfplane (s := vertexSet square \ {square 2}) (a := -1) (b := -1) (c := -1) ?_ _ hi
      · simp [sq2] at this; linarith
      · rintro u ⟨hu, hne⟩
        rcases square_mem u hu with rfl | rfl | rfl | rfl
        · simp [sq0]
        · simp [sq1]
        · exact absurd rfl hne
        · simp [sq3]
    · have := convexHull_halfplane (s := vertexSet square \ {square 3}) (a := 1) (b := -1) (c := 0) ?_ _ hi
      · simp [sq3] at this; linarith
      · rintro u ⟨hu, hne⟩
        rcases square_mem u hu with rfl | rfl | rfl | rfl
        · simp [sq0]
        · simp [sq1]
        · simp [sq2]
        · exact absurd rfl hne


/-- The point `(-5/2, 1/2)`. -/
noncomputable def q₀ : ℝ² := !₂[-5/2, 1/2]
/-- The point `(5/2, 3/2)`. -/
noncomputable def q₁ : ℝ² := !₂[5/2, 3/2]

@[category API, AMS 37 52]
lemma square_cases {u : ℝ²} (hu : u ∈ vertexSet square) :
    (u 0 = 0 ∧ u 1 = 0) ∨ (u 0 = 1 ∧ u 1 = 0) ∨ (u 0 = 1 ∧ u 1 = 1) ∨
      (u 0 = 0 ∧ u 1 = 1) := by
  rcases square_mem u hu with rfl | rfl | rfl | rfl
  · simp [sq0]
  · simp [sq1]
  · simp [sq2]
  · simp [sq3]

/-- Sanity check: from `(-5/2, 1/2)`, the vertex `(0, 1)` of the unit square is seen from the
right. -/
@[category test, AMS 37 52]
theorem isRightSupportVertex_square_q₀ :
    IsRightSupportVertex (vertexSet square) q₀ (square 3) := by
  refine ⟨⟨3, rfl⟩, fun u hu hne => ?_⟩
  rcases square_cases hu with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [det2, sq3, q₀, h0, h1]; norm_num
  · simp [det2, sq3, q₀, h0, h1]; norm_num
  · simp [det2, sq3, q₀, h0, h1]; norm_num
  · exact absurd (by ext i; fin_cases i <;> simp [sq3, h0, h1]) hne

/-- Sanity check: the outer billiard map about the unit square sends `(-5/2, 1/2)` to
`(5/2, 3/2)`. -/
@[category test, AMS 37 52]
theorem outerStep_square_q₀ : OuterStep (vertexSet square) q₀ q₁ := by
  refine ⟨square 3, isRightSupportVertex_square_q₀, ?_⟩
  ext i; fin_cases i <;> simp [sq3, q₀, q₁] <;> norm_num

/-- Sanity check: a periodic bi-infinite sequence has bounded range, so a periodic outer billiard
orbit is never unbounded. -/
@[category test, AMS 37 52]
theorem isBounded_range_of_periodic (x : ℤ → ℝ²) {m : ℤ} (hm0 : m ≠ 0)
    (hm : Function.Periodic x m) : Bornology.IsBounded (Set.range x) := by
  have hfin : (Set.range x).Finite := by
    refine ((Finset.Ico (0 : ℤ) (m.natAbs : ℤ)).finite_toSet.image x).subset ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨k % (m.natAbs : ℤ), ?_, ?_⟩
    · simp only [Finset.coe_Ico, Set.mem_Ico]
      have hpos : 0 < (m.natAbs : ℤ) := by
        have := Int.natAbs_pos.mpr hm0; omega
      exact ⟨Int.emod_nonneg k hpos.ne', Int.emod_lt_of_pos k hpos⟩
    · have hk : k = k % (m.natAbs : ℤ) + m.natAbs * (k / (m.natAbs : ℤ)) :=
        (Int.emod_add_mul_ediv k _).symm
      have hper : Function.Periodic x ((m.natAbs : ℤ)) := by
        rcases Int.natAbs_eq m with h | h
        · rw [← h] at *; exact hm
        · have := hm.neg
          rw [← neg_eq_iff_eq_neg.mp h.symm] at this
          exact this
      have hp := hper.int_mul (k / (m.natAbs : ℤ))
      show x (k % (m.natAbs : ℤ)) = x k
      conv_rhs => rw [hk, mul_comm ((m.natAbs : ℤ)) (k / (m.natAbs : ℤ))]
      exact (hp _).symm
  exact hfin.isBounded

/-- Sanity check: the constant orbit, were the outer billiard map to fix a point, is bounded. -/
@[category test, AMS 37 52]
theorem isBounded_range_const (c : ℝ²) : Bornology.IsBounded (Set.range fun _ : ℤ => c) := by
  simp

end OuterBilliards
