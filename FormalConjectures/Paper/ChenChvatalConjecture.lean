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
# The Chen–Chvátal conjecture

In a finite metric space $(X, d)$, a point $y$ lies *metrically between* $x$ and $z$ if
$d(x, y) + d(y, z) = d(x, z)$. For any two distinct points $u, v in X$, the *metric line*
determined by $u$ and $v$ is
$$overline{uv} = {x in X : d(x, u) + d(u, v) = d(x, v) lor d(u, x) + d(x, v) = d(u, v)
  lor d(u, v) + d(v, x) = d(u, x)}.$$
A metric line is *universal* if it contains every point of $X$.

Conjectured by Chen and Chvátal [ChCh08] as a metric-space generalization of the classical
de Bruijn–Erdős theorem (1948), the **Chen–Chvátal conjecture** asserts that every finite metric
space on $n ge 2$ points either has a universal line or determines at least $n$ distinct metric
lines.

Chvátal [Ch14] proved the conjecture for ${1, 2}$-metric spaces (all nonzero distances in
${1, 2}$), and Aboulker, Matamala, Rochet, and Zamora [ABCT18] established several graph-metric
cases, but the general conjecture (and even the ${1, 2, 3}$-metric case) remains open.

*References:*
- [ChCh08] X. Chen and V. Chvátal, *Problems related to a de Bruijn–Erdős theorem*,
  Discrete Appl. Math. 156 (2008), 2101–2108.
  [doi:10.1016/j.dam.2007.05.036](https://doi.org/10.1016/j.dam.2007.05.036)
- [Ch14] V. Chvátal, *A de Bruijn–Erdős theorem in 1-2 metric spaces*,
  Czechoslovak Math. J. 64 (2014), 45–51.
  [doi:10.1007/s10587-014-0081-1](https://doi.org/10.1007/s10587-014-0081-1)
- [ABCT18] P. Aboulker, M. Matamala, P. Rochet, and J. Zamora, *A new class of graphs that
  satisfies the Chen–Chvátal conjecture*, J. Graph Theory 87 (2018), 77–88.
  [doi:10.1002/jgt.22142](https://doi.org/10.1002/jgt.22142)
-/

@[expose] public section

namespace ChenChvatalConjecture

/-- Metric betweenness: `y` lies between `x` and `z` if `dist x y + dist y z = dist x z`. -/
def Between {X : Type*} [MetricSpace X] (x y z : X) : Prop :=
  dist x y + dist y z = dist x z

/-- The *metric line* determined by two points `u` and `v` in a metric space `X` is the set of
all points `x` such that one of `x, u, v` lies metrically between the other two. -/
def metricLine {X : Type*} [MetricSpace X] (u v : X) : Set X :=
  {x : X | Between x u v ∨ Between u x v ∨ Between u v x}

/-- The set of all metric lines determined by pairs of distinct points in `X`. -/
def metricLines (X : Type*) [MetricSpace X] : Set (Set X) :=
  {L : Set X | ∃ u v : X, u ≠ v ∧ L = metricLine u v}

/-- A metric space `X` has a *universal line* if some metric line equals `Set.univ`. -/
def HasUniversalLine (X : Type*) [MetricSpace X] : Prop :=
  Set.univ ∈ metricLines X

/--
**The Chen–Chvátal conjecture (2008).**

Every finite metric space on $n ge 2$ points either has a universal metric line or determines at
least $n$ distinct metric lines.
-/
@[category research open, AMS 5 51]
theorem chen_chvatal_conjecture (X : Type*) [MetricSpace X] [Fintype X]
    (hX : 2 ≤ Fintype.card X) :
    HasUniversalLine X ∨ Fintype.card X ≤ (metricLines X).ncard := by
  sorry

/--
**The Chen–Chvátal conjecture for ${1, 2, 3}$-metric spaces.**

While Chvátal [Ch14] proved the conjecture when all nonzero distances lie in ${1, 2}$, the
analogous statement for nonzero distances in ${1, 2, 3}$ remains open.
-/
@[category research open, AMS 5 51]
theorem chen_chvatal_conjecture.variants.dist_one_two_three (X : Type*) [MetricSpace X] [Fintype X]
    (hX : 2 ≤ Fintype.card X)
    (hd : ∀ u v : X, u ≠ v → dist u v = 1 ∨ dist u v = 2 ∨ dist u v = 3) :
    HasUniversalLine X ∨ Fintype.card X ≤ (metricLines X).ncard := by
  sorry

/-- Every metric line `metricLine u v` contains `u`. -/
@[category API, AMS 5 51]
theorem mem_metricLine_left {X : Type*} [MetricSpace X] (u v : X) :
    u ∈ metricLine u v := by
  right; left
  simp [Between]

/-- Every metric line `metricLine u v` contains `v`. -/
@[category API, AMS 5 51]
theorem mem_metricLine_right {X : Type*} [MetricSpace X] (u v : X) :
    v ∈ metricLine u v := by
  right; left
  simp [Between]

/-- Metric lines are symmetric in their two defining points: `metricLine u v = metricLine v u`. -/
@[category API, AMS 5 51]
theorem metricLine_comm {X : Type*} [MetricSpace X] (u v : X) :
    metricLine u v = metricLine v u := by
  ext x
  simp only [metricLine, Set.mem_ofPred_eq, Between]
  constructor
  · rintro (h | h | h)
    · right; right; rw [dist_comm v u, dist_comm u x, dist_comm v x]; linarith
    · right; left; rw [dist_comm v x, dist_comm x u, dist_comm v u]; linarith
    · left; rw [dist_comm x v, dist_comm v u, dist_comm x u]; linarith
  · rintro (h | h | h)
    · right; right; rw [dist_comm u v, dist_comm v x, dist_comm u x]; linarith
    · right; left; rw [dist_comm u x, dist_comm x v, dist_comm u v]; linarith
    · left; rw [dist_comm x u, dist_comm u v, dist_comm x v]; linarith

/-- Sanity check: every 2-point metric space has a universal line. -/
@[category test, AMS 5 51]
theorem chen_chvatal_card_two (X : Type*) [MetricSpace X] [Fintype X]
    (hX : Fintype.card X = 2) :
    HasUniversalLine X := by
  classical
  obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset X).card = 2 from hX)
  refine ⟨u, v, huv, ?_⟩
  ext x
  simp only [Set.mem_univ, true_iff]
  have hx : x ∈ ({u, v} : Finset X) := huniv ▸ Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact mem_metricLine_left _ _
  · exact mem_metricLine_right _ _

/-- Sanity check: every 3-point metric space satisfies the Chen–Chvátal conjecture. -/
@[category test, AMS 5 51]
theorem chen_chvatal_card_three (X : Type*) [MetricSpace X] [Fintype X]
    (hX : Fintype.card X = 3) :
    HasUniversalLine X ∨ Fintype.card X ≤ (metricLines X).ncard := by
  classical
  by_cases hU : HasUniversalLine X
  · exact Or.inl hU
  · right
    rw [hX]
    obtain ⟨a, b, c, hab, hac, hbc, huniv⟩ :=
      Finset.card_eq_three.mp (show (Finset.univ : Finset X).card = 3 from hX)
    have hall : ∀ y : X, y = a ∨ y = b ∨ y = c := by
      intro y
      have hy : y ∈ ({a, b, c} : Finset X) := huniv ▸ Finset.mem_univ y
      simpa using hy
    have hline : ∀ u v : X, u ≠ v → metricLine u v = {u, v} := by
      intro u v huv
      ext x
      constructor
      · intro hx
        by_contra hxv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxv
        apply hU
        refine ⟨u, v, huv, ?_⟩
        ext y
        simp only [Set.mem_univ, true_iff]
        have hy : y = u ∨ y = v ∨ y = x := by
          rcases hall u with rfl | rfl | rfl <;>
          rcases hall v with rfl | rfl | rfl <;>
          rcases hall x with rfl | rfl | rfl <;>
          rcases hall y with rfl | rfl | rfl <;>
          simp_all
        rcases hy with rfl | rfl | rfl
        · exact mem_metricLine_left _ _
        · exact mem_metricLine_right _ _
        · exact hx
      · rintro (rfl | rfl)
        · exact mem_metricLine_left _ _
        · exact mem_metricLine_right _ _
    have hsub : ({({a, b} : Set X), {b, c}, {a, c}} : Set (Set X)) ⊆ metricLines X := by
      intro L hL
      rcases hL with rfl | rfl | rfl
      · exact ⟨a, b, hab, (hline a b hab).symm⟩
      · exact ⟨b, c, hbc, (hline b c hbc).symm⟩
      · exact ⟨a, c, hac, (hline a c hac).symm⟩
    have h12 : ({a, b} : Set X) ≠ {b, c} := by
      intro h
      have : a ∈ ({b, c} : Set X) := h ▸ Set.mem_insert a {b}
      rcases this with rfl | rfl <;> contradiction
    have h13 : ({a, b} : Set X) ≠ {a, c} := by
      intro h
      have : b ∈ ({a, c} : Set X) := h ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
      rcases this with rfl | rfl
      · exact hab rfl
      · exact hbc rfl
    have h23 : ({b, c} : Set X) ≠ {a, c} := by
      intro h
      have : b ∈ ({a, c} : Set X) := h ▸ Set.mem_insert b {c}
      rcases this with rfl | rfl
      · exact hab rfl
      · exact hbc rfl
    have hcard3 : ({({a, b} : Set X), {b, c}, {a, c}} : Set (Set X)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair h23]
      simp [h12, h13]
    calc
      3 = ({({a, b} : Set X), {b, c}, {a, c}} : Set (Set X)).ncard := hcard3.symm
      _ ≤ (metricLines X).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Sanity check: in any finite metric space on `n ≥ 3` points where all distinct pairs are at
distance `1` (the discrete metric), there is no universal line and there are at least `n`
distinct metric lines (in fact `n.choose 2`). -/
@[category test, AMS 5 51]
theorem chen_chvatal_discrete (X : Type*) [MetricSpace X] [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X)
    (hd : ∀ u v : X, u ≠ v → dist u v = 1) :
    ¬ HasUniversalLine X ∧ Fintype.card X ≤ (metricLines X).ncard := by
  have hline : ∀ u v : X, u ≠ v → metricLine u v = {u, v} := by
    intro u v huv
    ext x
    constructor
    · intro hx
      by_contra hxv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxv
      rcases hxv with ⟨hxu, hxv⟩
      rcases hx with h | h | h <;>
        simp only [Between, hd x u hxu, hd u v huv, hd x v hxv,
          hd u x (Ne.symm hxu), hd v x (Ne.symm hxv)] at h <;> linarith
    · rintro (rfl | rfl)
      · exact mem_metricLine_left _ _
      · exact mem_metricLine_right _ _
  constructor
  · rintro ⟨u, v, huv, hU⟩
    have huniv : (Set.univ : Set X) = {u, v} := hU.trans (hline u v huv)
    have hcard : Fintype.card X ≤ 2 := by
      have : (Finset.univ : Finset X) ⊆ {u, v} := by
        intro x _
        have : x ∈ ({u, v} : Set X) := huniv ▸ Set.mem_univ x
        simpa using this
      calc
        Fintype.card X = (Finset.univ : Finset X).card := rfl
        _ ≤ ({u, v} : Finset X).card := Finset.card_le_card this
        _ ≤ 2 := Finset.card_le_two
    omega
  · let pairs : Finset (Finset X) := (Finset.univ : Finset X).powersetCard 2
    have hsub : ((pairs.image (fun s : Finset X => (s : Set X))) : Set (Set X)) ⊆
        metricLines X := by
      intro L hL
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_powersetCard, pairs] at hL
      rcases hL with ⟨s, ⟨-, hs2⟩, rfl⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs2
      refine ⟨u, v, huv, ?_⟩
      rw [hline u v huv]
      simp
    have hinj : Set.InjOn (fun s : Finset X => (s : Set X)) (pairs : Set (Finset X)) := by
      intro s₁ _ s₂ _ h
      exact Finset.coe_injective h
    have hcard_img : (pairs.image (fun s : Finset X => (s : Set X))).card =
        (Fintype.card X).choose 2 := by
      rw [Finset.card_image_of_injOn hinj]
      simp [pairs, Finset.card_powersetCard]
    have hchoose : Fintype.card X ≤ (Fintype.card X).choose 2 := by
      rw [Nat.choose_two_right]
      have h1 : 2 ≤ Fintype.card X - 1 := by omega
      have h2 : 2 * Fintype.card X ≤ Fintype.card X * (Fintype.card X - 1) := by
        nlinarith
      omega
    calc
      Fintype.card X ≤ (Fintype.card X).choose 2 := hchoose
      _ = (pairs.image (fun s : Finset X => (s : Set X))).card := hcard_img.symm
      _ = ((pairs.image (fun s : Finset X => (s : Set X))) : Set (Set X)).ncard :=
        (Set.ncard_coe_finset _).symm
      _ ≤ (metricLines X).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Sanity check: every finite subset `S ⊆ ℝ` of size at least `2` (with the induced real
metric) has a universal line, namely the line determined by its minimum and maximum elements. -/
@[category test, AMS 5 51]
theorem chen_chvatal_finset_real (S : Finset ℝ) (hS : 2 ≤ S.card) :
    HasUniversalLine {x : ℝ // x ∈ S} := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let a : {x : ℝ // x ∈ S} := ⟨S.min' hne, Finset.min'_mem S hne⟩
  let b : {x : ℝ // x ∈ S} := ⟨S.max' hne, Finset.max'_mem S hne⟩
  have hab : a ≠ b := by
    intro h
    have heq : S.min' hne = S.max' hne := congrArg Subtype.val h
    have hsub : S ⊆ {S.min' hne} := by
      intro x hx
      rw [Finset.mem_singleton]
      exact le_antisymm (heq ▸ Finset.le_max' S x hx) (Finset.min'_le S x hx)
    have hle : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  refine ⟨a, b, hab, ?_⟩
  ext x
  simp only [Set.mem_univ, true_iff]
  right; left
  change dist (a : ℝ) (x : ℝ) + dist (x : ℝ) (b : ℝ) = dist (a : ℝ) (b : ℝ)
  have hax : (a : ℝ) ≤ (x : ℝ) := Finset.min'_le S x.1 x.2
  have hxb : (x : ℝ) ≤ (b : ℝ) := Finset.le_max' S x.1 x.2
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hax),
      abs_of_nonpos (sub_nonpos.mpr hxb),
      abs_of_nonpos (sub_nonpos.mpr (hax.trans hxb))]
  ring

end ChenChvatalConjecture
