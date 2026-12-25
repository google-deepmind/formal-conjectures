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
public import FormalConjectures.ErdosProblems.«658»

/-!
# Ben Green's Open Problem 20

Find reasonable density bounds for instances of the multidimensional Szemerédi theorem.
Green singles out axis-parallel squares in finite vector spaces and three-dimensional corners.

*References:*
- [Gr26] [Ben Green's Open Problem 20](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.20)
- [So04] J. Solymosi, [A note on a question of Erdős and Graham](https://personal.math.ubc.ca/~solymosi/sajatcikkek/square.pdf).
- [JLLOS25] M. Jaber, Y. P. Liu, S. Lovett, A. Ostuni and M. Sawhney,
  [Quasipolynomial bounds for the corners theorem](https://arxiv.org/abs/2504.07006).
- [Pe24] S. Peluse, [Subsets of $\mathbb{F}_p^n\times\mathbb{F}_p^n$ without L-shaped
  configurations](https://doi.org/10.1112/S0010437X2300756X).
-/

@[expose] public section

namespace Green20

open Finset Filter

/-- No axis-parallel square in $A$ has common step in $D$. -/
def SquareFreeOn {G : Type*} [Add G] (D : Finset G) (A : Finset (G × G)) : Prop :=
  ∀ u ∈ A, ∀ h ∈ D, (u.1 + h, u.2) ∈ A → (u.1, u.2 + h) ∈ A → (u.1 + h, u.2 + h) ∉ A

instance {G : Type*} [Add G] [DecidableEq G] (D : Finset G) (A : Finset (G × G)) :
    Decidable (SquareFreeOn D A) := by
  unfold SquareFreeOn
  infer_instance

/-- The largest size of a subset of $B$ avoiding squares with common step in $D$. -/
def squareMax {G : Type*} [Add G] [DecidableEq G] (B : Finset (G × G)) (D : Finset G) : ℕ :=
  (B.powerset.filter (SquareFreeOn D)).sup Finset.card

section
variable {G : Type*} [Add G] {A B : Finset (G × G)} {D : Finset G}

@[category API, AMS 5 11]
theorem not_squareFreeOn_iff : ¬ SquareFreeOn D A ↔
    ∃ x y : G, ∃ h ∈ D, (x, y) ∈ A ∧ (x + h, y) ∈ A ∧ (x, y + h) ∈ A ∧ (x + h, y + h) ∈ A := by
  constructor
  · intro hn
    unfold SquareFreeOn at hn
    push Not at hn
    obtain ⟨⟨x, y⟩, hxy, h, hd, hx, hy, hxy'⟩ := hn
    exact ⟨x, y, h, hd, hxy, hx, hy, hxy'⟩
  · rintro ⟨x, y, h, hd, hxy, hx, hy, hxy'⟩ hfree
    exact hfree (x, y) hxy h hd hx hy hxy'

variable [DecidableEq G]

@[category API, AMS 5 11]
theorem card_le_squareMax (hAB : A ⊆ B) (hA : SquareFreeOn D A) : A.card ≤ squareMax B D :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hAB, hA⟩)

@[category API, AMS 5 11]
theorem exists_card_eq_squareMax (B : Finset (G × G)) (D : Finset G) :
    ∃ A ⊆ B, SquareFreeOn D A ∧ A.card = squareMax B D := by
  have hne : (B.powerset.filter (SquareFreeOn D)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, fun _ hu ↦ by simp at hu⟩⟩
  obtain ⟨A, hA, hcard⟩ := exists_mem_eq_sup _ hne Finset.card
  obtain ⟨hAB, hfree⟩ := mem_filter.mp hA
  exact ⟨A, mem_powerset.mp hAB, hfree, hcard.symm⟩

end

/-- The integer grid $[N]^2$, with both coordinates starting at $1$. -/
def box (N : ℕ) : Finset (ℕ × ℕ) := Icc 1 N ×ˢ Icc 1 N

/-- The largest size of a subset of $[N]^2$ containing no square with positive side length. -/
def rBox (N : ℕ) : ℕ := squareMax (box N) (Ico 1 N)

@[category API, AMS 5 11]
theorem rBox_le (N : ℕ) : rBox N ≤ N ^ 2 := by
  obtain ⟨A, hAB, _, hcard⟩ := exists_card_eq_squareMax (box N) (Ico 1 N)
  change A.card = rBox N at hcard
  rw [← hcard]
  simpa [box, pow_two] using card_le_card hAB

@[category test, AMS 5 11]
theorem rBox_two : rBox 2 = 3 := by decide

/-- Every eight-point subset contains a square. Removing the centre and one outer corner
gives a seven-point witness. -/
@[category test, AMS 5 11]
theorem rBox_three : rBox 3 = 7 := by
  apply le_antisymm
  · obtain ⟨A, hAB, hfree, hcard⟩ := exists_card_eq_squareMax (box 3) (Ico 1 3)
    change A.card = rBox 3 at hcard
    by_contra! h
    obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (show 8 ≤ A.card by omega)
    have hbad : ∀ S ∈ (box 3).powersetCard 8, ¬ SquareFreeOn (Ico 1 3) S := by
      decide +kernel
    apply hbad B (mem_powersetCard.mpr ⟨hBA.trans hAB, hB⟩)
    intro u hu d hd hx hy hxy
    exact hfree u (hBA hu) d hd (hBA hx) (hBA hy) (hBA hxy)
  · let A := ((box 3).erase (2, 2)).erase (1, 1)
    calc
      7 = A.card := by decide
      _ ≤ rBox 3 := card_le_squareMax (A := A) (by decide) (by decide)

/-- The extremal size for squares with nonzero common step in $(\mathbb F_p^n)^2$. -/
def rField (p : ℕ) [Fact p.Prime] (n : ℕ) : ℕ :=
  squareMax (univ : Finset (𝔽 p n × 𝔽 p n)) (univ.erase 0)

/-- The extremal density $r(n)/M(n)$ is $O(1/\log_m M(n))$ for some fixed $m \ge 1$. -/
def FiniteLogBound (r : ℕ → ℕ) (M : ℕ → ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ((fun n ↦ (r n : ℝ)) ≪ fun n ↦ M n / (Real.log^[m]) (M n))

/-- For each fixed prime $p$, does the largest square-free subset of $(\mathbb F_p^n)^2$
have density of finite logarithmic type as $n$ tends to infinity? This is the first open
instance singled out in [Gr26]. -/
@[category research open, question, AMS 5 11]
theorem green_20 : ∀ (p : ℕ) [Fact p.Prime],
    FiniteLogBound (rField p) (fun n ↦ ((p : ℝ) ^ n) ^ 2) := by
  sorry

/-- Does the largest subset of $[N]^2$ avoiding axis-parallel squares of positive integer
side length have density of finite logarithmic type? -/
@[category research open, question, AMS 5 11]
theorem green_20.variants.integer_squares :
    FiniteLogBound rBox (fun N ↦ (N : ℝ) ^ 2) := by
  sorry

/-- $A$ contains no three-dimensional corner with a common nonzero step. -/
def Corner3Free {G : Type*} [AddZeroClass G] (A : Finset (G × G × G)) : Prop :=
  ∀ x y z h : G, h ≠ 0 → (x, y, z) ∈ A → (x + h, y, z) ∈ A →
    (x, y + h, z) ∈ A → (x, y, z + h) ∉ A

/-- The largest size of a corner-free subset of $(\mathbb F_p^n)^3$. -/
noncomputable def rCorner3 (p : ℕ) [Fact p.Prime] (n : ℕ) : ℕ :=
  open scoped Classical in
  ((univ : Finset (𝔽 p n × 𝔽 p n × 𝔽 p n)).powerset.filter Corner3Free).sup Finset.card

/-- For each fixed prime $p$, does the largest subset of $(\mathbb F_p^n)^3$ avoiding
three-dimensional corners have density of finite logarithmic type [Gr26]? -/
@[category research open, question, AMS 5 11]
theorem green_20.variants.three_dimensional_corners : ∀ (p : ℕ) [Fact p.Prime],
    FiniteLogBound (rCorner3 p) (fun n ↦ ((p : ℝ) ^ n) ^ 3) := by
  sorry

/-- The integer-grid square theorem [So04, Theorem 1.1] gives $r_\square(N)=o(N^2)$. -/
@[category research solved, AMS 5 11]
theorem green_20.variants.integer_squares_qualitative :
    (fun N : ℕ ↦ (rBox N : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro δ hδ
  filter_upwards [Erdos658.erdos_658 δ hδ] with N hN
  obtain ⟨A, hAB, hfree, hcard⟩ := exists_card_eq_squareMax (box N) (Ico 1 N)
  change A.card = rBox N at hcard
  have hlt : (rBox N : ℝ) < δ * (N : ℝ) ^ 2 := by
    by_contra! hdense
    obtain ⟨a, b, d, hd, hab, hx, hy, hxy⟩ := hN A hAB (by simpa only [hcard] using hdense)
    have ha := (mem_Icc.mp (mem_product.mp (hAB hab)).1).1
    have had := (mem_Icc.mp (mem_product.mp (hAB hx)).1).2
    exact hfree (a, b) hab d (mem_Ico.mpr ⟨hd, by omega⟩) hx hy hxy
  simpa [Real.norm_eq_abs] using hlt.le

/-- Theorem 1.1 of [JLLOS25] bounds the density of a corner-free set in $G^2$ by
$\exp(-c(\log |G|)^{1/600})$ with an absolute $c>0$. -/
@[category research solved, AMS 5 11]
theorem green_20.variants.jaber_liu_lovett_ostuni_sawhney :
    ∃ c > (0 : ℝ), ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G],
      ∀ A : Finset (G × G), IsCornerFree (A : Set (G × G)) →
        let q : ℝ := Fintype.card G
        (A.card : ℝ) ≤ q ^ 2 * Real.exp (-c * (Real.log q) ^ (1 / 600 : ℝ)) := by
  sorry

/-- $A$ contains no nontrivial copy of the four-point L-shape in [Pe24]. -/
def LShapeFree {G : Type*} [AddZeroClass G] (A : Finset (G × G)) : Prop :=
  ∀ x y h : G, h ≠ 0 → (x, y) ∈ A → (x + h, y) ∈ A → (x + h + h, y) ∈ A → (x, y + h) ∉ A

/-- Theorem 1.2 of [Pe24] gives an $O_p(1/\log_m(p^n))$ density bound for sets avoiding
the L-shape in $(\mathbb F_p^n)^2$ for primes $p \ge 11$. -/
@[category research solved, AMS 5 11]
theorem green_20.variants.peluse :
    ∃ m : ℕ, 0 < m ∧ ∀ (p : ℕ) [Fact p.Prime], 11 ≤ p → ∃ C > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ A : Finset (𝔽 p n × 𝔽 p n), LShapeFree A →
        let q := (p : ℝ) ^ n
        (A.card : ℝ) ≤ C * q ^ 2 / (Real.log^[m]) q := by
  sorry

end Green20
