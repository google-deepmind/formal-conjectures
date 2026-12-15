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
# The continuous periodic tiling conjecture in the plane, and the periodic tiling conjecture

A finite set $F \subseteq \mathbb{Z}^d$ *tiles* $\mathbb{Z}^d$ by translations if there is a set
$A \subseteq \mathbb{Z}^d$ such that every point of $\mathbb{Z}^d$ is uniquely $f + a$ with
$f \in F$ and $a \in A$. The periodic tiling conjecture asserts that every such $F$ also tiles
$\mathbb{Z}^d$ with a translation set $A$ that is invariant under a subgroup of finite index.

Greenfeld and Tao ask (Question 10.2 of [arxiv/2211.15847]) whether the continuous periodic tiling
conjecture holds in $\mathbb{R}^2$: does every bounded measurable set of positive measure that
tiles $\mathbb{R}^2$ by translations, up to null sets, also tile it with a fully periodic
translation set? This is open. It is known for topological disks [Ke92] and for convex tiles in
every dimension [Ve54], [McM80], and it fails in $\mathbb{R}^3$ [OAI26].

*References:*
- [LW96] J. C. Lagarias and Y. Wang, *Tiling the line with translates of one tile*,
  Invent. Math. 124 (1996), 341–365.
- [Ne77] D. J. Newman, *Tesselation of integers*, J. Number Theory 9 (1977), 107–111.
- [Bh20] S. Bhattacharya, *Periodicity and decidability of tilings of $\mathbb{Z}^2$*,
  Amer. J. Math. 142 (2020), 255–266.
- [Ke92] R. Kenyon, *Rigidity of planar tilings*, Invent. Math. 107 (1992), 637–651.
- [Ve54] B. A. Venkov, *On a class of Euclidean polyhedra*,
  Vestnik Leningrad Univ. Ser. Mat. Fiz. Him. 9 (1954), 11–31.
- [McM80] P. McMullen, *Convex bodies which tile space by translation*,
  Mathematika 27 (1980), 113–121.
- [arxiv/2211.15847](https://arxiv.org/abs/2211.15847)
  **A counterexample to the periodic tiling conjecture**
  by *Rachel Greenfeld and Terence Tao*, Ann. of Math. 200 (2024), 301–363.
- [OAI26] OpenAI, *A translational tile with no fully periodic tiling in dimension three*.
  OpenAI Math Release preprint (2026).
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-translational-tile-with-no-fully-periodic-tiling-in-dimension-three-September-23-2026/paper.pdf
-/

@[expose] public section

namespace Arxiv.«2211.15847»

open MeasureTheory

section Lattice

variable {G : Type*} [AddCommGroup G]

/-- `F` tiles `G` with translation set `A`: every element of `G` is uniquely `f + a` with
`f ∈ F` and `a ∈ A`. -/
def Tiles (F : Finset G) (A : Set G) : Prop :=
  Function.Bijective (fun p : ↥F × A => (p.1 : G) + (p.2 : G))

/-- `v` is a period of `A`. -/
def IsPeriod (A : Set G) (v : G) : Prop :=
  ∀ x : G, x + v ∈ A ↔ x ∈ A

/-- `A` is fully periodic: it is invariant under translation by a subgroup of finite index. -/
def FullyPeriodic (A : Set G) : Prop :=
  ∃ P : AddSubgroup G, P.FiniteIndex ∧ ∀ v ∈ P, IsPeriod A v

open scoped Classical in
/-- A lattice tiling has exactly one contributing translate at each point. -/
@[category API, AMS 5 52]
theorem tiles_iff_sum_eq_one (F : Finset G) (A : Set G) :
    Tiles F A ↔ ∀ t : G, (∑ a ∈ F, if t - a ∈ A then 1 else 0 : ℕ) = 1 := by
  rw [Tiles, Function.bijective_iff_existsUnique]
  refine forall_congr' fun t => ?_
  simp only [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one_iff_existsUnique,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hu⟩
    change (a : G) + b = t at hab
    refine ⟨a, ⟨a.2, by rw [← hab, add_sub_cancel_left]; exact b.2⟩, ?_⟩
    rintro x ⟨hx, h⟩
    exact congrArg (fun p : ↥F × A => (p.1 : G))
      (hu (⟨x, hx⟩, ⟨t - x, h⟩) (add_sub_cancel _ _))
  · rintro ⟨a, ⟨ha, h⟩, hu⟩
    refine ⟨(⟨a, ha⟩, ⟨t - a, h⟩), add_sub_cancel _ _, ?_⟩
    rintro ⟨x, y⟩ hxy
    change (x : G) + y = t at hxy
    have hy : t - x = (y : G) := by rw [← hxy, add_sub_cancel_left]
    have hx := hu x ⟨x.2, hy.symm ▸ y.2⟩
    exact Prod.ext (Subtype.ext hx) (Subtype.ext (by simpa only [hx] using hy.symm))

open scoped Classical in
/-- If $F$ tiles the integers with translation set $A$, another finite set tiles with $A$
exactly when it has the same size and covers each point of one interval of length
$\max F - \min F$ exactly once. -/
@[category API, AMS 5 52]
theorem Tiles.iff_card_and_window {F : Finset ℤ} {A : Set ℤ} (h : Tiles F A)
    (hF : F.Nonempty) (K : Finset ℤ) (s : ℤ) :
    Tiles K A ↔ K.card = F.card ∧ ∀ i ∈ Set.Ico s (s + (F.max' hF - F.min' hF)),
      (∑ b ∈ K, if i - b ∈ A then 1 else 0 : ℕ) = 1 := by
  let c (i : ℤ) : ℕ := ∑ b ∈ K, if i - b ∈ A then 1 else 0
  have mass (t : ℤ) : ∑ a ∈ F, c (t - a) = K.card := by
    unfold c
    rw [Finset.sum_comm]
    trans ∑ _b ∈ K, (1 : ℕ)
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [sub_right_comm t _ b]
      exact (tiles_iff_sum_eq_one F A).mp h (t - b)
    simp
  rw [tiles_iff_sum_eq_one]
  constructor
  · intro hk
    change ∀ i, c i = 1 at hk
    exact ⟨by simpa [hk] using (mass 0).symm, fun i _ => hk i⟩
  rintro ⟨hc, hw⟩ i
  change c i = 1
  -- Twice the distance to the midpoint decreases when we solve for an endpoint.
  induction i using WellFounded.induction
      (measure fun i : ℤ => (2 * (i - s) - (F.max' hF - F.min' hF) + 1).natAbs).wf with
  | h i ih =>
    by_cases hi : i ∈ Set.Ico s (s + (F.max' hF - F.min' hF))
    · exact hw i hi
    rw [Set.mem_Ico] at hi
    let a := if i < s then F.max' hF else F.min' hF
    have ha : a ∈ F := by
      unfold a
      split
      · exact F.max'_mem hF
      · exact F.min'_mem hF
    have rest : ∑ b ∈ F.erase a, c (i + a - b) = ∑ _b ∈ F.erase a, 1 := by
      refine Finset.sum_congr rfl fun b hb => ih _ ?_
      obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
      have hmin := F.min'_le b hb
      have hmax := F.le_max' b hb
      change Int.natAbs _ < Int.natAbs _
      unfold a at *
      split at * <;> omega
    have eq := (mass (i + a)).trans hc
    rw [← Finset.sum_erase_add _ _ ha, rest, add_sub_cancel_right] at eq
    exact Nat.add_left_cancel (eq.trans (by simpa using (Finset.card_erase_add_one ha).symm :
      F.card = (∑ _b ∈ F.erase a, 1) + 1))

end Lattice

section Euclidean

variable {d : ℕ}

/-- The union of the unit cubes `z + [0, 1]^d` over `z ∈ F`. -/
def Thickening (F : Finset (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  {x | ∃ z ∈ F, x - (fun i => (z i : ℝ)) ∈ Set.Icc 0 1}

/-- `Ω` tiles `ℝ^d` with translation set `A` up to a null set: almost every `x` is `ω + a` with
`ω ∈ Ω` for exactly one `a ∈ A`. -/
def AETiles (Ω A : Set (Fin d → ℝ)) : Prop :=
  ∀ᵐ x ∂volume, ∃! a : A, x - (a : Fin d → ℝ) ∈ Ω

/-- `A ⊆ ℝ^d` is fully periodic: every vector of some lattice of rank `d` is a period. -/
def EuclideanFullyPeriodic (A : Set (Fin d → ℝ)) : Prop :=
  ∃ b : Module.Basis (Fin d) ℝ (Fin d → ℝ),
    ∀ v ∈ (Submodule.span ℤ (Set.range b)).toAddSubgroup, IsPeriod A v

end Euclidean

/--
**The continuous periodic tiling conjecture in the plane** ([arxiv/2211.15847], Question 10.2):
if a bounded measurable set $\Sigma \subseteq \mathbb{R}^2$ of positive measure tiles
$\mathbb{R}^2$ by translations, up to null sets, does it also tile $\mathbb{R}^2$ with a fully
periodic translation set?

This is open. It holds when $\Sigma$ is a topological disk [Ke92] and when $\Sigma$ is convex
[Ve54], [McM80]. The analogous statements hold in $\mathbb{R}$ [LW96] and fail in $\mathbb{R}^3$
[OAI26]; see `periodic_tiling_conjecture.variants.euclidean_dim_three`.
-/
@[category research open, question, AMS 5 52]
theorem continuous_periodic_tiling_conjecture_dim_two :
    ∀ Ω : Set (Fin 2 → ℝ), Bornology.IsBounded Ω → NullMeasurableSet Ω volume →
      0 < volume Ω → (∃ A, AETiles Ω A) → ∃ A, AETiles Ω A ∧ EuclideanFullyPeriodic A := by
  sorry

/--
**The periodic tiling conjecture** [LW96]: if a finite set $F \subseteq \mathbb{Z}^d$ tiles
$\mathbb{Z}^d$ by translations, then it also tiles $\mathbb{Z}^d$ with a fully periodic
translation set.

It is false. Greenfeld and Tao disproved it in a large dimension $d$
[arxiv/2211.15847]. An internal OpenAI model found a counterexample in dimension three in
September 2026 [OAI26]; see `periodic_tiling_conjecture.variants.dim_three` and OpenAI's Lean
proof.
-/
@[category research solved, AMS 5 52]
theorem periodic_tiling_conjecture :
    ¬ ∀ (d : ℕ) (F : Finset (Fin d → ℤ)), (∃ A, Tiles F A) →
      ∃ A, Tiles F A ∧ FullyPeriodic A := by
  sorry

/--
The periodic tiling conjecture fails in $\mathbb{Z}^3$: there is a finite tile of
$\mathbb{Z}^3$ with no fully periodic tiling. Greenfeld and Tao asked whether this holds
[arxiv/2211.15847]; it was proved by an internal OpenAI model in September 2026 [OAI26].
-/
@[category research solved, AMS 5 52]
theorem periodic_tiling_conjecture.variants.dim_three :
    ∃ F : Finset (Fin 3 → ℤ), (∃ A, Tiles F A) ∧ ∀ A, Tiles F A → ¬ FullyPeriodic A := by
  sorry

/--
The periodic tiling conjecture holds in dimensions $d \le 2$: Newman proved it for $d = 1$
[Ne77] and Bhattacharya for $d = 2$ [Bh20]. OpenAI's Lean proof includes both cases, as the
minimality part of its statement.
-/
@[category research solved, AMS 5 52]
theorem periodic_tiling_conjecture.variants.dim_le_two (d : ℕ) (hd : d ≤ 2)
    (F : Finset (Fin d → ℤ)) (hF : ∃ A, Tiles F A) : ∃ A, Tiles F A ∧ FullyPeriodic A := by
  sorry

/--
The Euclidean version fails in $\mathbb{R}^3$: the union of unit cubes over the tile of
`periodic_tiling_conjecture.variants.dim_three` tiles $\mathbb{R}^3$ by translations, up to null
sets, but never with a fully periodic translation set [OAI26]. The case of $\mathbb{R}^2$ is open;
see `continuous_periodic_tiling_conjecture_dim_two`.
-/
@[category research solved, AMS 5 52]
theorem periodic_tiling_conjecture.variants.euclidean_dim_three :
    ∃ F : Finset (Fin 3 → ℤ), (∃ A, AETiles (Thickening F) A) ∧
      ∀ A, AETiles (Thickening F) A → ¬ EuclideanFullyPeriodic A := by
  sorry

/--
The statement of OpenAI's Lean proof [OAI26]: a nonempty finite tile of $\mathbb{Z}^3$ with no
fully periodic tiling, whose union of unit cubes tiles $\mathbb{R}^3$ but never periodically,
and $3$ is the least dimension with such a tile.
-/
@[category research solved, AMS 5 52]
theorem periodic_tiling_conjecture.variants.openai :
    (∃ T : Finset (Fin 3 → ℤ), T.Nonempty ∧
      (∃ A : Set (Fin 3 → ℤ), Tiles T A) ∧
      (∀ A : Set (Fin 3 → ℤ), Tiles T A → ¬ FullyPeriodic A) ∧
      (∃ A : Set (Fin 3 → ℝ), AETiles (Thickening T) A) ∧
      (∀ A : Set (Fin 3 → ℝ), AETiles (Thickening T) A → ¬ EuclideanFullyPeriodic A)) ∧
    IsLeast {d : ℕ | ∃ T : Finset (Fin d → ℤ), T.Nonempty ∧ (∃ A, Tiles T A) ∧
      ∀ A, Tiles T A → ¬ FullyPeriodic A} 3 := by
  sorry

/-- A counterexample in dimension three refutes the periodic tiling conjecture. -/
@[category test, AMS 5 52]
theorem periodic_tiling_conjecture_of_dim_three
    (h : type_of% periodic_tiling_conjecture.variants.dim_three) :
    type_of% periodic_tiling_conjecture := by
  intro hall
  obtain ⟨F, hF, hno⟩ := h
  obtain ⟨A, hA, hper⟩ := hall 3 F hF
  exact hno A hA hper

/-- OpenAI's Lean statement gives the counterexample in dimension three. -/
@[category test, AMS 5 52]
theorem periodic_tiling_conjecture.variants.dim_three_of_openai
    (h : type_of% periodic_tiling_conjecture.variants.openai) :
    type_of% periodic_tiling_conjecture.variants.dim_three := by
  obtain ⟨⟨F, -, hF, hno, -⟩, -⟩ := h
  exact ⟨F, hF, hno⟩

/-- OpenAI's Lean statement gives the Euclidean counterexample in dimension three. -/
@[category test, AMS 5 52]
theorem periodic_tiling_conjecture.variants.euclidean_dim_three_of_openai
    (h : type_of% periodic_tiling_conjecture.variants.openai) :
    type_of% periodic_tiling_conjecture.variants.euclidean_dim_three := by
  obtain ⟨⟨F, -, -, -, hF, hno⟩, -⟩ := h
  exact ⟨F, hF, hno⟩

/-- The minimality part of OpenAI's Lean statement gives the cases $d \le 2$. -/
@[category test, AMS 5 52]
theorem periodic_tiling_conjecture.variants.dim_le_two_of_openai
    (h : type_of% periodic_tiling_conjecture.variants.openai) :
    type_of% periodic_tiling_conjecture.variants.dim_le_two := by
  intro d hd F hF
  by_contra hno
  push Not at hno
  obtain ⟨A, hA⟩ := hF
  obtain ⟨⟨f, a⟩, -⟩ := hA.2 0
  have h3 : 3 ≤ d := h.2.2 ⟨F, ⟨f, f.2⟩, ⟨A, hA⟩, hno⟩
  omega

end Arxiv.«2211.15847»
