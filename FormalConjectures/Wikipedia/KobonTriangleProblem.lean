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
# The Kobon triangle problem

The *Kobon triangle problem*, posed by Kobon Fujimura, asks for the largest number $N(k)$ of
non-overlapping triangles formed by an arrangement of $k$ lines in the plane.

A triangle of an arrangement is a bounded triangular region whose three sides lie on three lines
of the arrangement and whose interior is not crossed by any other line of the arrangement.

Tamura proved $N(k) \leq \lfloor k(k-2)/3 \rfloor$ for $k \ge 3$. Clément and Bader proposed
that this bound cannot be reached when $k \equiv 0, 2 \pmod 6$, but their argument has a gap for
arrangements with multiple intersection points, so this improvement is still regarded as
conjectural for unrestricted arrangements. The exact value of $N(k)$ is known for
$k \leq 13$ and for several larger values, but is open in general.

*References:*
- [Wikipedia: Kobon triangle problem](https://en.wikipedia.org/wiki/Kobon_triangle_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [OEIS A006066](https://oeis.org/A006066)
- N. Bartholdi, J. Blanc, S. Loisel, *On simple arrangements of lines and pseudo-lines in
  $\mathbb{P}^2$ and $\mathbb{R}^2$ with the maximum number of triangles*, Contemp. Math. 453
  (2008), 105–116.
-/

@[expose] public section

open Finset

namespace KobonTriangleProblem

/-- A point of the plane. -/
abbrev Point := ℝ × ℝ

/-- A line $a x + b y = c$ in the plane, with $(a, b) \neq (0, 0)$. -/
structure Line where
  a : ℝ
  b : ℝ
  c : ℝ
  not_both_zero : a ≠ 0 ∨ b ≠ 0

/-- The value of $a x + b y - c$ at a point. Its sign tells which side of the line the point is
on. -/
def Line.eval (l : Line) (p : Point) : ℝ := l.a * p.1 + l.b * p.2 - l.c

/-- A point lies on a line. -/
def Line.Contains (l : Line) (p : Point) : Prop := l.eval p = 0

/-- A line is *normalized* when its equation is written as $y = \alpha x + \beta$, or as
$x = \beta$ if the line is vertical. Every line has exactly one normalized equation, so a
`Finset` of normalized lines contains no line twice. -/
def Line.Normalized (l : Line) : Prop := l.b = 1 ∨ (l.b = 0 ∧ l.a = 1)

/-- Two lines are parallel when their normals are proportional. -/
def Line.Parallel (l m : Line) : Prop := l.a * m.b = m.a * l.b

/-- The intersection point of two lines (meaningful when they are not parallel). -/
noncomputable def Line.intersection (l m : Line) : Point :=
  ((l.c * m.b - m.c * l.b) / (l.a * m.b - m.a * l.b),
    (l.a * m.c - m.a * l.c) / (l.a * m.b - m.a * l.b))

/-- Three lines form a triangle of the arrangement `L` when they belong to `L`, no two of them
are parallel, they are not concurrent, and no line of `L` passes through the interior of the
triangle they bound. A point is inside the triangle when, for each of the three lines, it lies on
the same side as the intersection of the other two. -/
def FormsTriangle (L : Finset Line) (l₁ l₂ l₃ : Line) : Prop :=
  l₁ ∈ L ∧ l₂ ∈ L ∧ l₃ ∈ L ∧
  ¬ l₁.Parallel l₂ ∧ ¬ l₂.Parallel l₃ ∧ ¬ l₁.Parallel l₃ ∧
  ¬ l₃.Contains (l₁.intersection l₂) ∧
  ∀ m ∈ L, ∀ p : Point, m.Contains p →
    ¬ (0 < l₁.eval p * l₁.eval (l₂.intersection l₃) ∧
       0 < l₂.eval p * l₂.eval (l₁.intersection l₃) ∧
       0 < l₃.eval p * l₃.eval (l₁.intersection l₂))

/-- The triangles formed by an arrangement, as unordered triples of lines. -/
noncomputable def triangles (L : Finset Line) : Finset (Finset Line) := by
  classical
  exact L.powerset.filter fun T => ∃ l₁ l₂ l₃ : Line,
    T = {l₁, l₂, l₃} ∧ l₁ ≠ l₂ ∧ l₂ ≠ l₃ ∧ l₁ ≠ l₃ ∧ FormsTriangle L l₁ l₂ l₃

/-- The number of triangles formed by an arrangement of lines. -/
noncomputable def triangleCount (L : Finset Line) : ℕ := (triangles L).card

/-- The largest number $N(k)$ of non-overlapping triangles formed by $k$ lines. -/
noncomputable def kobonNumber (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ L : Finset Line, (∀ l ∈ L, l.Normalized) ∧ L.card = k ∧ triangleCount L = n}

/-- The answer to the Kobon triangle problem. -/
def kobon_triangle_problem.answer : ℕ → ℕ := sorry

/--
**The Kobon triangle problem.** What is the largest number $N(k)$ of non-overlapping triangles
whose sides lie on an arrangement of $k$ lines in the plane?
-/
@[category research open, question value, AMS 5 51 52]
theorem kobon_triangle_problem (k : ℕ) : kobonNumber k = kobon_triangle_problem.answer k := by
  sorry


/-- Two lines are equal when their coefficients agree. -/
@[category API, AMS 51]
theorem Line.ext_iff' (l m : Line) : l = m ↔ l.a = m.a ∧ l.b = m.b ∧ l.c = m.c := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨ha, hb, hc⟩
    cases l; cases m; simp_all

/-- The line $y = 0$. -/
def lineY0 : Line := { a := 0, b := 1, c := 0, not_both_zero := Or.inr one_ne_zero }
/-- The line $x = 0$. -/
def lineX0 : Line := { a := 1, b := 0, c := 0, not_both_zero := Or.inl one_ne_zero }
/-- The line $x + y = 1$. -/
def lineD1 : Line := { a := 1, b := 1, c := 1, not_both_zero := Or.inl one_ne_zero }
/-- The line $y = x$. -/
def lineDiag : Line := { a := -1, b := 1, c := 0, not_both_zero := Or.inr one_ne_zero }

noncomputable instance : DecidableEq Line := Classical.decEq _

/-- The arrangement of the three lines $x = 0$, $y = 0$ and $x + y = 1$. -/
noncomputable def triangleArrangement : Finset Line := {lineX0, lineY0, lineD1}


/-- Membership in the three-line arrangement. -/
@[category API, AMS 5 51 52]
theorem mem_triangleArrangement (m : Line) :
    m ∈ triangleArrangement ↔ m = lineX0 ∨ m = lineY0 ∨ m = lineD1 := by
  simp [triangleArrangement]

@[category API, AMS 5 51 52]
theorem lineX0_ne_lineY0 : lineX0 ≠ lineY0 := by
  rw [Ne, Line.ext_iff']; simp [lineX0, lineY0]
@[category API, AMS 5 51 52]
theorem lineX0_ne_lineD1 : lineX0 ≠ lineD1 := by
  rw [Ne, Line.ext_iff']; simp [lineX0, lineD1]
@[category API, AMS 5 51 52]
theorem lineY0_ne_lineD1 : lineY0 ≠ lineD1 := by
  rw [Ne, Line.ext_iff']; simp [lineY0, lineD1]

/-- The three lines $x = 0$, $y = 0$, $x + y = 1$ bound the triangle with vertices
$(0,0)$, $(1,0)$, $(0,1)$. -/
@[category API, AMS 5 51 52]
theorem formsTriangle_triangleArrangement :
    FormsTriangle triangleArrangement lineX0 lineY0 lineD1 := by
  refine ⟨by simp [triangleArrangement], by simp [triangleArrangement],
    by simp [triangleArrangement], ?_, ?_, ?_, ?_, ?_⟩
  · simp [Line.Parallel, lineX0, lineY0]
  · simp [Line.Parallel, lineY0, lineD1]
  · simp [Line.Parallel, lineX0, lineD1]
  · simp [Line.Contains, Line.eval, Line.intersection, lineX0, lineY0, lineD1]
  · intro m hm p hp h
    rw [mem_triangleArrangement] at hm
    obtain ⟨h1, h2, h3⟩ := h
    rcases hm with rfl | rfl | rfl
    · have e : lineX0.eval p = 0 := by simpa [Line.Contains] using hp
      rw [e, zero_mul] at h1
      exact lt_irrefl _ h1
    · have e : lineY0.eval p = 0 := by simpa [Line.Contains] using hp
      rw [e, zero_mul] at h2
      exact lt_irrefl _ h2
    · have e : lineD1.eval p = 0 := by simpa [Line.Contains] using hp
      rw [e, zero_mul] at h3
      exact lt_irrefl _ h3

/-- The three lines $x = 0$, $y = 0$, $x + y = 1$ form exactly one triangle. -/
@[category test, AMS 5 51 52]
theorem triangleCount_triangleArrangement : triangleCount triangleArrangement = 1 := by
  classical
  have hmem : ({lineX0, lineY0, lineD1} : Finset Line) ∈ triangles triangleArrangement := by
    simp only [triangles, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx => hx, lineX0, lineY0, lineD1, rfl, lineX0_ne_lineY0, lineY0_ne_lineD1,
      lineX0_ne_lineD1, formsTriangle_triangleArrangement⟩
  have hsub : triangles triangleArrangement ⊆ {{lineX0, lineY0, lineD1}} := by
    intro T hT
    simp only [triangles, Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨hTL, l₁, l₂, l₃, rfl, h12, h23, h13, hF⟩ := hT
    rw [Finset.mem_singleton]
    have key : ∀ l ∈ triangleArrangement, l = lineX0 ∨ l = lineY0 ∨ l = lineD1 :=
      fun l hl => (mem_triangleArrangement l).mp hl
    have m1 := key l₁ hF.1
    have m2 := key l₂ hF.2.1
    have m3 := key l₃ hF.2.2.1
    have hcard : ({l₁, l₂, l₃} : Finset Line).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23])]
      simp
    have hsub' : ({l₁, l₂, l₃} : Finset Line) ⊆ triangleArrangement := hTL
    have hcardeq : ({l₁, l₂, l₃} : Finset Line) = triangleArrangement := by
      apply Finset.eq_of_subset_of_card_le hsub'
      rw [hcard]
      have : triangleArrangement.card ≤ 3 := by
        unfold triangleArrangement
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
      omega
    exact hcardeq
  have heq : triangles triangleArrangement = {{lineX0, lineY0, lineD1}} :=
    Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
  simp [triangleCount, heq]

/-- The arrangement of the three lines $x = 0$, $y = 0$ and $y = x$, which meet at the origin. -/
noncomputable def concurrentArrangement : Finset Line := {lineX0, lineY0, lineDiag}

@[category API, AMS 5 51 52]
theorem mem_concurrentArrangement (m : Line) :
    m ∈ concurrentArrangement ↔ m = lineX0 ∨ m = lineY0 ∨ m = lineDiag := by
  simp [concurrentArrangement]

@[category API, AMS 5 51 52]
theorem lineX0_ne_lineDiag : lineX0 ≠ lineDiag := by
  rw [Ne, Line.ext_iff']; simp [lineX0, lineDiag]
@[category API, AMS 5 51 52]
theorem lineY0_ne_lineDiag : lineY0 ≠ lineDiag := by
  rw [Ne, Line.ext_iff']; simp [lineY0, lineDiag]

/-- A three-element subset of a set with at most three elements `a`, `b`, `c` is `{a, b, c}`. -/
@[category API, AMS 5 51 52]
theorem eq_triple_of_card_three {L T : Finset Line} {a b c : Line} (hTL : T ⊆ L)
    (hL : ∀ l ∈ L, l = a ∨ l = b ∨ l = c) (hT : T.card = 3) (hL3 : L.card ≤ 3) : T = {a, b, c} := by
  have hsub' : T ⊆ ({a, b, c} : Finset Line) := by
    intro l hl
    rcases hL l (hTL hl) with rfl | rfl | rfl <;> simp
  have hcard3 : ({a, b, c} : Finset Line).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  apply Finset.eq_of_subset_of_card_le hsub'
  have hle : L.card ≤ 3 := hL3
  have : ({a, b, c} : Finset Line).card ≤ T.card := by
    -- `T` has three elements and is contained in `{a, b, c}`
    by_contra hlt
    push Not at hlt
    have hle' := Finset.card_le_card hsub'
    omega
  exact this

/-- The three concurrent lines $x = 0$, $y = 0$, $y = x$ form no triangle. -/
@[category test, AMS 5 51 52]
theorem triangleCount_concurrentArrangement : triangleCount concurrentArrangement = 0 := by
  classical
  rw [triangleCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro T hT
  simp only [triangles, Finset.mem_filter, Finset.mem_powerset] at hT
  obtain ⟨hTL, l₁, l₂, l₃, rfl, h12, h23, h13, hF⟩ := hT
  have hcard : ({l₁, l₂, l₃} : Finset Line).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23])]
    simp
  have hL3 : concurrentArrangement.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have hT3 : ({l₁, l₂, l₃} : Finset Line) = {lineX0, lineY0, lineDiag} :=
    eq_triple_of_card_three hTL (fun l hl => (mem_concurrentArrangement l).mp hl) hcard hL3
  have hconc := hF.2.2.2.2.2.2.1
  have e1 : l₁ = lineX0 ∨ l₁ = lineY0 ∨ l₁ = lineDiag :=
    (mem_concurrentArrangement l₁).mp hF.1
  have e2 : l₂ = lineX0 ∨ l₂ = lineY0 ∨ l₂ = lineDiag :=
    (mem_concurrentArrangement l₂).mp hF.2.1
  have e3 : l₃ = lineX0 ∨ l₃ = lineY0 ∨ l₃ = lineDiag :=
    (mem_concurrentArrangement l₃).mp hF.2.2.1
  apply hconc
  rcases e1 with rfl | rfl | rfl <;> rcases e2 with rfl | rfl | rfl <;> rcases e3 with rfl | rfl | rfl <;>
    first
    | exact absurd rfl h12
    | exact absurd rfl h23
    | exact absurd rfl h13
    | simp [Line.Contains, Line.eval, Line.intersection, lineX0, lineY0, lineDiag]

/-- An arrangement of two lines forms no triangle. -/
@[category test, AMS 5 51 52]
theorem triangleCount_two_lines : triangleCount {lineX0, lineY0} = 0 := by
  classical
  rw [triangleCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro T hT
  simp only [triangles, Finset.mem_filter, Finset.mem_powerset] at hT
  obtain ⟨hTL, l₁, l₂, l₃, rfl, h12, h23, h13, -⟩ := hT
  have hcard : ({l₁, l₂, l₃} : Finset Line).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23])]
    simp
  have h2 : ({lineX0, lineY0} : Finset Line).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have := Finset.card_le_card hTL
  omega

end KobonTriangleProblem
