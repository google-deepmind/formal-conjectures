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
# The Meir–Moser Square and Rectangle Packing Problems

*References:*
* [MM68] A. Meir and L. Moser, *On packing of squares and cubes*, Journal of Combinatorial
  Theory **5** (1968), 126–134.
* [Pa98] M. M. Paulhus, *An algorithm for packing squares*, Journal of Combinatorial Theory,
  Series A **82** (1998), 147–157.
* [Ta22] T. Tao, *Perfectly packing a square by squares of nearly harmonic sidelength*,
  arXiv:2202.03594 (2022).

Meir and Moser (1968) posed two famous open packing problems in the plane:
1. Can the axis-aligned squares of side lengths $1/n$ for $n \ge 2$ (whose total area is
   $\sum_{n=2}^\infty 1/n^2 = \pi^2/6 - 1$) be packed with pairwise disjoint interiors into a
   rectangle of area $\pi^2/6 - 1$?
2. Can the axis-aligned rectangles of dimensions $1/n \times 1/(n+1)$ for $n \ge 1$ (whose total
   area is $\sum_{n=1}^\infty \frac{1}{n(n+1)} = 1$) be packed with pairwise disjoint interiors
   into the unit square $[0, 1]^2$?

Both problems remain open.
-/

@[expose] public section

namespace MeirMoserPacking

/-- An axis-aligned rectangle `[x, x + w] × [y, y + h]` in `ℝ²` with positive width and height. -/
structure Rect where
  x : ℝ
  y : ℝ
  w : ℝ
  h : ℝ
  hw : 0 < w
  hh : 0 < h

/-- A rectangle is contained in the box `[0, W] × [0, H]`. -/
def Rect.containedIn (r : Rect) (W H : ℝ) : Prop :=
  0 ≤ r.x ∧ r.x + r.w ≤ W ∧ 0 ≤ r.y ∧ r.y + r.h ≤ H

/-- Two axis-aligned rectangles have disjoint interiors iff they are separated along either
the horizontal or vertical axis. -/
def Rect.disjointInt (r₁ r₂ : Rect) : Prop :=
  r₁.x + r₁.w ≤ r₂.x ∨ r₂.x + r₂.w ≤ r₁.x ∨ r₁.y + r₁.h ≤ r₂.y ∨ r₂.y + r₂.h ≤ r₁.y

/-- A family of axis-aligned rectangles forms a packing in `[0, W] × [0, H]` if every rectangle
lies inside `[0, W] × [0, H]` and distinct rectangles have pairwise disjoint interiors. -/
def IsPacking {ι : Type*} (R : ι → Rect) (W H : ℝ) : Prop :=
  (∀ i, (R i).containedIn W H) ∧ Pairwise (fun i j => (R i).disjointInt (R j))

/--
**Meir–Moser Square Packing Conjecture** (Meir–Moser, 1968):
The squares of side lengths $1/n$ for $n \ge 2$ can be packed (axis-aligned, with pairwise
disjoint interiors) into a rectangle of area $\pi^2/6 - 1$.
-/
@[category research open, AMS 52]
theorem meir_moser_square_packing :
    ∃ (W H : ℝ), 0 < W ∧ 0 < H ∧ W * H = Real.pi ^ 2 / 6 - 1 ∧
      ∃ R : {n : ℕ // 2 ≤ n} → Rect,
        IsPacking R W H ∧
        ∀ n, (R n).w = 1 / (n.1 : ℝ) ∧ (R n).h = 1 / (n.1 : ℝ) := by
  sorry

/--
**Meir–Moser Rectangle Packing Conjecture** (Meir–Moser, 1968):
The rectangles of dimensions $1/n \times 1/(n+1)$ for $n \ge 1$ (allowing $90^\circ$
axis-aligned rotations) can be packed with pairwise disjoint interiors into the unit square
$[0, 1]^2$.
-/
@[category research open, AMS 52]
theorem meir_moser_rectangle_packing :
    ∃ R : {n : ℕ // 1 ≤ n} → Rect,
      IsPacking R 1 1 ∧
      ∀ n, ((R n).w = 1 / (n.1 : ℝ) ∧ (R n).h = 1 / ((n.1 : ℝ) + 1)) ∨
           ((R n).w = 1 / ((n.1 : ℝ) + 1) ∧ (R n).h = 1 / (n.1 : ℝ)) := by
  sorry

/-- Disjointness of rectangle interiors is symmetric. -/
@[category API, AMS 52]
theorem Rect.disjointInt_symm {r₁ r₂ : Rect} (h : r₁.disjointInt r₂) : r₂.disjointInt r₁ := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The first two squares (sides $1/2$ and $1/3$) cannot be packed into a *square* of area
$\pi^2/6 - 1$, because any packing of them requires side length at least $1/2 + 1/3 = 5/6$,
whereas $(5/6)^2 = 25/36 > \pi^2/6 - 1$. This explains why Meir–Moser asks for a rectangle. -/
@[category test, AMS 52]
theorem two_squares_not_in_area_square :
    ¬ ∃ (S : ℝ), 0 < S ∧ S * S = Real.pi ^ 2 / 6 - 1 ∧
        ∃ R : Fin 2 → Rect,
          IsPacking R S S ∧
          (R 0).w = 1 / 2 ∧ (R 0).h = 1 / 2 ∧
          (R 1).w = 1 / 3 ∧ (R 1).h = 1 / 3 := by
  rintro ⟨S, hS, harea, R, ⟨hcont, hdisj⟩, hw0, hh0, hw1, hh1⟩
  have hc0 := hcont 0
  have hc1 := hcont 1
  have hd := hdisj (by decide : (0 : Fin 2) ≠ 1)
  have hS56 : (5 : ℝ) / 6 ≤ S := by
    rcases hd with h | h | h | h <;> linarith [hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2,
      hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2]
  have hsq : (25 : ℝ) / 36 ≤ S * S := by nlinarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- By contrast, the first two squares (sides $1/2$ and $1/3$) *do* pack into a rectangle of
area $\pi^2/6 - 1$. -/
@[category test, AMS 52]
theorem two_squares_in_area_rectangle :
    ∃ (W H : ℝ), 0 < W ∧ 0 < H ∧ W * H = Real.pi ^ 2 / 6 - 1 ∧
      ∃ R : Fin 2 → Rect,
        IsPacking R W H ∧
        (R 0).w = 1 / 2 ∧ (R 0).h = 1 / 2 ∧
        (R 1).w = 1 / 3 ∧ (R 1).h = 1 / 3 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hA : (5 : ℝ) / 12 < Real.pi ^ 2 / 6 - 1 := by nlinarith
  refine ⟨5 / 6, (Real.pi ^ 2 / 6 - 1) / (5 / 6), by norm_num, by positivity, by field_simp, ?_⟩
  let r0 : Rect := ⟨0, 0, 1 / 2, 1 / 2, by norm_num, by norm_num⟩
  let r1 : Rect := ⟨1 / 2, 0, 1 / 3, 1 / 3, by norm_num, by norm_num⟩
  refine ⟨![r0, r1], ⟨?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · intro i
    fin_cases i
    · refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
      dsimp [r0]; linarith
    · refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
      dsimp [r1]; linarith
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inl (by norm_num))
    · exact absurd rfl hij

/-- The first three Meir–Moser rectangles ($1 \times 1/2$, $1/2 \times 1/3$, and
$1/3 \times 1/4$) pack into the unit square $[0, 1]^2$. -/
@[category test, AMS 52]
theorem first_three_rectangles_in_unit_square :
    ∃ R : Fin 3 → Rect,
      IsPacking R 1 1 ∧
      (R 0).w = 1 ∧ (R 0).h = 1 / 2 ∧
      (R 1).w = 1 / 2 ∧ (R 1).h = 1 / 3 ∧
      (R 2).w = 1 / 3 ∧ (R 2).h = 1 / 4 := by
  let r0 : Rect := ⟨0, 0, 1, 1 / 2, by norm_num, by norm_num⟩
  let r1 : Rect := ⟨0, 1 / 2, 1 / 2, 1 / 3, by norm_num, by norm_num⟩
  let r2 : Rect := ⟨1 / 2, 1 / 2, 1 / 3, 1 / 4, by norm_num, by norm_num⟩
  refine ⟨![r0, r1, r2], ⟨?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i
    fin_cases i <;> exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inr (Or.inr (Or.inl (by norm_num)))
    · exact Or.inr (Or.inr (Or.inl (by norm_num)))
    · exact Or.inr (Or.inr (Or.inr (by norm_num)))
    · exact absurd rfl hij
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inr (Or.inr (by norm_num)))
    · exact Or.inr (Or.inl (by norm_num))
    · exact absurd rfl hij

end MeirMoserPacking
