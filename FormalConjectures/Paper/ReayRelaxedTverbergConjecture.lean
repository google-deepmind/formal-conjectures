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
# Reay's relaxed Tverberg conjecture (1979)

Tverberg's theorem says that any $(r - 1)(d + 1) + 1$ points in $\mathbb{R}^d$ admit a
partition into $r$ parts whose convex hulls have a common point. Reay asked whether the
same number of points is still required if one only asks that every two of the $r$ convex
hulls intersect. Equivalently, he conjectured that there exists a configuration of
$(r - 1)(d + 1)$ points in $\mathbb{R}^d$ such that every partition into $r$ parts has two
parts with disjoint convex hulls.

The conjecture is known for $d \le 2$, for $r = 2$, and in several further ranges proved
by Perles and Sigron. The general case remains open.

*References:*
* J. R. Reay, *Several generalizations of Tverberg's theorem*,
  Israel J. Math. **34** (1979), 238–244.
  [doi:10.1007/BF02760885](https://doi.org/10.1007/BF02760885)
* M. A. Perles and M. Sigron, *Some variations of Tverberg's theorem*,
  [arXiv:0710.4668](https://arxiv.org/abs/0710.4668)
* J. A. De Loera, X. Goaoc, F. Meunier, and N. Mustafa,
  *The discrete yet ubiquitous theorems of Carathéodory, Helly, Sperner, Tucker, and Tverberg*,
  Bull. Amer. Math. Soc. **56** (2019), 415–511;
  see also the survey [arXiv:1712.06119](https://arxiv.org/abs/1712.06119), §4.3.
-/

@[expose] public section

namespace ReayRelaxedTverbergConjecture

/-- The points of the part labelled `i` by an `r`-colouring `f` of a configuration `C`. -/
def partPoints {n r d : ℕ} (C : Fin n → EuclideanSpace ℝ (Fin d)) (f : Fin n → Fin r)
    (i : Fin r) : Set (EuclideanSpace ℝ (Fin d)) :=
  C '' {j | f j = i}

/-- The sum of the coordinates of a point of $\mathbb{R}^d$. -/
def coordSum {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, x i

/-- The vertices of the standard simplex in $\mathbb{R}^d$: the origin and the standard
basis vectors. -/
noncomputable def stdSimplex (d : ℕ) : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases 0 fun i => EuclideanSpace.single i 1

/--
**Reay's relaxed Tverberg conjecture (1979).**

For every $d \ge 1$ and $r \ge 2$ there exist $(r - 1)(d + 1)$ points in $\mathbb{R}^d$
such that every partition of those points into $r$ parts has two parts whose convex hulls
are disjoint.
-/
@[category research open, AMS 52]
theorem reay_relaxed_tverberg_conjecture {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) :
    ∃ C : Fin ((r - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d),
      ∀ f : Fin ((r - 1) * (d + 1)) → Fin r,
        ∃ i k : Fin r, i ≠ k ∧
          Disjoint (convexHull ℝ (partPoints C f i)) (convexHull ℝ (partPoints C f k)) := by
  sorry

/-- The empty set has empty convex hull, so an empty part is disjoint from every other hull. -/
@[category test, AMS 52]
theorem convexHull_partPoints_empty {n r d : ℕ} (C : Fin n → EuclideanSpace ℝ (Fin d))
    (f : Fin n → Fin r) {i : Fin r} (hi : ∀ j, f j ≠ i) :
    convexHull ℝ (partPoints C f i) = ∅ := by
  have hpart : partPoints C f i = ∅ := by
    ext x
    constructor
    · rintro ⟨j, hj, _⟩
      exact (hi j hj).elim
    · intro hx
      exact hx.elim
  simp [hpart]

/-- A common intersection point of all part hulls implies that every pair of part hulls
intersects. Pairwise intersection is therefore weaker than an $r$-wise Tverberg partition. -/
@[category test, AMS 52]
theorem pairwise_of_common_intersection {n r d : ℕ}
    (C : Fin n → EuclideanSpace ℝ (Fin d)) (f : Fin n → Fin r)
    (h : ∃ x, ∀ i : Fin r, x ∈ convexHull ℝ (partPoints C f i)) :
    ∀ i k : Fin r, ¬ Disjoint (convexHull ℝ (partPoints C f i))
      (convexHull ℝ (partPoints C f k)) := by
  obtain ⟨x, hx⟩ := h
  intro i k hdisj
  exact Set.disjoint_left.1 hdisj (hx i) (hx k)

/-- The coordinate sum of a finite linear combination is the corresponding combination of
coordinate sums. -/
@[category API, AMS 52]
lemma coordSum_sum {d : ℕ} {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin d)) :
    coordSum (∑ i, w i • z i) = ∑ i, w i * coordSum (z i) := by
  simp [coordSum, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The origin has coordinate sum $0$. -/
@[category test, AMS 52]
lemma coordSum_zero {d : ℕ} : coordSum (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [coordSum]

/-- Each standard basis vector has coordinate sum $1$. -/
@[category test, AMS 52]
lemma coordSum_single {d : ℕ} (i : Fin d) :
    coordSum (EuclideanSpace.single i (1 : ℝ)) = 1 := by
  simp [coordSum, PiLp.single_apply]

/-- Every standard simplex vertex other than the origin has coordinate sum $1$. -/
@[category test, AMS 52]
lemma coordSum_stdSimplex_of_ne_zero {d : ℕ} {i : Fin (d + 1)} (hi : i ≠ 0) :
    coordSum (stdSimplex d i) = 1 := by
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
  simp [stdSimplex, coordSum_single]

/-- If every point of a set has coordinate sum $1$, then so does every point of its convex
hull. -/
@[category API, AMS 52]
lemma coordSum_eq_one_of_mem_convexHull {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : ∀ x ∈ s, coordSum x = 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ s) : coordSum x = 1 := by
  obtain ⟨ι, _, w, z, _, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  rw [coordSum_sum]
  simp_rw [hs _ (hz _), mul_one]
  exact hw1

/-- If a set of standard simplex vertices omits the origin, every point of its convex hull
has coordinate sum $1$. -/
@[category API, AMS 52]
lemma coordSum_eq_one_of_stdSimplex_omit_zero {d : ℕ} {s : Set (Fin (d + 1))}
    (hs : (0 : Fin (d + 1)) ∉ s) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ (stdSimplex d '' s)) : coordSum x = 1 := by
  refine coordSum_eq_one_of_mem_convexHull ?_ hx
  rintro _ ⟨i, hi, rfl⟩
  exact coordSum_stdSimplex_of_ne_zero fun h0 => hs (h0 ▸ hi)

/-- If a set of standard simplex vertices omits the basis vector $e_k$, then the $k$-th
coordinate vanishes on the convex hull. -/
@[category API, AMS 52]
lemma coord_eq_zero_of_stdSimplex_omit_succ {d : ℕ} {s : Set (Fin (d + 1))} {k : Fin d}
    (hk : k.succ ∉ s) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ (stdSimplex d '' s)) : x k = 0 := by
  obtain ⟨ι, _, w, z, _, _, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  have hz0 : ∀ i, z i k = 0 := by
    intro i
    obtain ⟨j, hj, hji⟩ := hz i
    rw [← hji]
    by_cases hjz : j = 0
    · simp [stdSimplex, hjz]
    · obtain ⟨t, rfl⟩ := Fin.eq_succ_of_ne_zero hjz
      have htk : t ≠ k := fun h => hk (h ▸ hj)
      simp [stdSimplex, htk]
  simp [hz0]

/-- The sum of those coordinates whose basis vertices lie in `B`. -/
noncomputable def coordSumOn {d : ℕ} (B : Set (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  open scoped Classical in
  ∑ k : Fin d, if k.succ ∈ B then x k else 0

/-- If `B` omits the origin, the restricted coordinate sum equals the full coordinate sum
on the convex hull of the corresponding simplex vertices. -/
@[category API, AMS 52]
lemma coordSumOn_eq_coordSum_of_omit_zero {d : ℕ} {B : Set (Fin (d + 1))}
    (_h0 : (0 : Fin (d + 1)) ∉ B) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ convexHull ℝ (stdSimplex d '' B)) :
    coordSumOn B x = coordSum x := by
  classical
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.succ ∈ B
  · simp [hk]
  · simp [hk, coord_eq_zero_of_stdSimplex_omit_succ hk hx]

/-- Complementary nonempty sets of standard simplex vertices have disjoint convex hulls. -/
@[category API, AMS 52]
lemma disjoint_convexHull_stdSimplex_split {d : ℕ} {A B : Set (Fin (d + 1))}
    (hAB : Disjoint A B) (hcover : A ∪ B = Set.univ) (_hA : A.Nonempty) (_hB : B.Nonempty) :
    Disjoint (convexHull ℝ (stdSimplex d '' A)) (convexHull ℝ (stdSimplex d '' B)) := by
  classical
  rw [Set.disjoint_left]
  intro x hxA hxB
  have h0 : (0 : Fin (d + 1)) ∈ A ∨ (0 : Fin (d + 1)) ∈ B := by
    have : (0 : Fin (d + 1)) ∈ A ∪ B := by simp [hcover]
    exact this
  have hmain : ∀ A B : Set (Fin (d + 1)), Disjoint A B → A ∪ B = Set.univ →
      ∀ x, x ∈ convexHull ℝ (stdSimplex d '' A) →
      x ∈ convexHull ℝ (stdSimplex d '' B) → (0 : Fin (d + 1)) ∈ A → False := by
    intro A B hAB hcover x hxA hxB h0A
    have h0B : (0 : Fin (d + 1)) ∉ B := fun hB0 => Set.disjoint_left.1 hAB h0A hB0
    have hsumB : coordSum x = 1 := coordSum_eq_one_of_stdSimplex_omit_zero h0B hxB
    have hrestrictB : coordSumOn B x = 1 := by
      rw [coordSumOn_eq_coordSum_of_omit_zero h0B hxB, hsumB]
    have hrestrictA : coordSumOn B x = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.succ ∈ B
      · have hkA : k.succ ∉ A := fun hA' => Set.disjoint_left.1 hAB hA' hk
        simp [hk, coord_eq_zero_of_stdSimplex_omit_succ hkA hxA]
      · simp [hk]
    exact one_ne_zero (hrestrictB.symm.trans hrestrictA)
  rcases h0 with h0A | h0B
  · exact (hmain A B hAB hcover x hxA hxB h0A).elim
  · exact (hmain B A hAB.symm (by rwa [Set.union_comm]) x hxB hxA h0B).elim

/-- The standard simplex vertices form a Reay witness for $r = 2$. -/
@[category test, AMS 52]
theorem reay_relaxed_tverberg_of_two {d : ℕ} :
    ∃ C : Fin ((2 - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d),
      ∀ f : Fin ((2 - 1) * (d + 1)) → Fin 2,
        ∃ i k : Fin 2, i ≠ k ∧
          Disjoint (convexHull ℝ (partPoints C f i)) (convexHull ℝ (partPoints C f k)) := by
  have hn : (2 - 1) * (d + 1) = d + 1 := by simp
  let C : Fin ((2 - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d) :=
    fun i => stdSimplex d (Fin.cast hn i)
  refine ⟨C, fun f => ?_⟩
  by_cases h0 : ∃ j, f j = 0
  · by_cases h1 : ∃ j, f j = 1
    · refine ⟨0, 1, by decide, ?_⟩
      let A : Set (Fin (d + 1)) := {j | f (Fin.cast hn.symm j) = 0}
      let B : Set (Fin (d + 1)) := {j | f (Fin.cast hn.symm j) = 1}
      have hpart0 : partPoints C f 0 = stdSimplex d '' A := by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨Fin.cast hn j, by simpa [A, C] using hj, by simp [C]⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨Fin.cast hn.symm j, by simpa [A] using hj, by simp [C]⟩
      have hpart1 : partPoints C f 1 = stdSimplex d '' B := by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨Fin.cast hn j, by simpa [B, C] using hj, by simp [C]⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨Fin.cast hn.symm j, by simpa [B] using hj, by simp [C]⟩
      rw [hpart0, hpart1]
      refine disjoint_convexHull_stdSimplex_split ?_ ?_ ?_ ?_
      · exact Set.disjoint_left.2 fun j hjA hjB =>
          zero_ne_one ((hjA : f _ = 0).symm.trans hjB)
      · ext j
        constructor
        · intro
          trivial
        · intro
          have : f (Fin.cast hn.symm j) = 0 ∨ f (Fin.cast hn.symm j) = 1 := by
            match f (Fin.cast hn.symm j) with
            | ⟨0, _⟩ => exact Or.inl rfl
            | ⟨1, _⟩ => exact Or.inr rfl
          exact this
      · obtain ⟨j, hj⟩ := h0
        exact ⟨Fin.cast hn j, by simpa [A] using hj⟩
      · obtain ⟨j, hj⟩ := h1
        exact ⟨Fin.cast hn j, by simpa [B] using hj⟩
    · refine ⟨1, 0, by decide, ?_⟩
      have hempty : ∀ j, f j ≠ 1 := fun j hj => h1 ⟨j, hj⟩
      simp [convexHull_partPoints_empty C f hempty]
  · refine ⟨0, 1, by decide, ?_⟩
    have hempty : ∀ j, f j ≠ 0 := fun j hj => h0 ⟨j, hj⟩
    simp [convexHull_partPoints_empty C f hempty]

/-- The two points $0$ and $1$ on the line form a Reay witness for $r = 2$ and $d = 1$. -/
@[category test, AMS 52]
theorem reay_relaxed_tverberg_dim_one_two :
    ∃ C : Fin ((2 - 1) * (1 + 1)) → EuclideanSpace ℝ (Fin 1),
      ∀ f : Fin ((2 - 1) * (1 + 1)) → Fin 2,
        ∃ i k : Fin 2, i ≠ k ∧
          Disjoint (convexHull ℝ (partPoints C f i)) (convexHull ℝ (partPoints C f k)) :=
  reay_relaxed_tverberg_of_two (d := 1)

/-- A configuration of $r - 1$ copies of $0$ and $r - 1$ copies of $1$ on the line. -/
noncomputable def lineWitness (r : ℕ) : Fin ((r - 1) * 2) → EuclideanSpace ℝ (Fin 1) :=
  fun i => if (i : ℕ) < r - 1 then 0 else EuclideanSpace.single 0 1

/-- There are exactly $r - 1$ indices of zeros, and $r - 1$ indices of ones, in
`lineWitness r`. -/
@[category API, AMS 52]
lemma card_lineWitness_zeros {r : ℕ} (_hr : 2 ≤ r) :
    Fintype.card {j : Fin ((r - 1) * 2) // (j : ℕ) < r - 1} = r - 1 := by
  have hle : r - 1 ≤ (r - 1) * 2 := Nat.le_mul_of_pos_right _ (by decide)
  let e : {j : Fin ((r - 1) * 2) // (j : ℕ) < r - 1} ≃ Fin (r - 1) :=
    { toFun := fun j => ⟨j.1, j.2⟩
      invFun := fun i => ⟨⟨i.1, lt_of_lt_of_le i.2 hle⟩, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- There are exactly $r - 1$ indices of ones in `lineWitness r`. -/
@[category API, AMS 52]
lemma card_lineWitness_ones {r : ℕ} (_hr : 2 ≤ r) :
    Fintype.card {j : Fin ((r - 1) * 2) // ¬ (j : ℕ) < r - 1} = r - 1 := by
  let e : {j : Fin ((r - 1) * 2) // ¬ (j : ℕ) < r - 1} ≃ Fin (r - 1) :=
    { toFun := fun j =>
        ⟨(j.1 : ℕ) - (r - 1), by
          have hj : (j.1 : ℕ) < (r - 1) * 2 := j.1.2
          have : ¬ (j.1 : ℕ) < r - 1 := j.2
          omega⟩
      invFun := fun i =>
        ⟨⟨(i : ℕ) + (r - 1), by
            have hi : (i : ℕ) < r - 1 := i.2
            omega⟩, by
            have hi : (i : ℕ) < r - 1 := i.2
            change ¬ (i : ℕ) + (r - 1) < r - 1
            omega⟩
      left_inv := fun j => by
        apply Subtype.ext
        apply Fin.ext
        have : ¬ (j.1 : ℕ) < r - 1 := j.2
        simp
        omega
      right_inv := fun i => by
        apply Fin.ext
        simp }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- On the line, $r - 1$ copies of $0$ and $r - 1$ copies of $1$ form a Reay witness. -/
@[category test, AMS 52]
theorem reay_relaxed_tverberg_dim_one {r : ℕ} (hr : 2 ≤ r) :
    ∃ C : Fin ((r - 1) * (1 + 1)) → EuclideanSpace ℝ (Fin 1),
      ∀ f : Fin ((r - 1) * (1 + 1)) → Fin r,
        ∃ i k : Fin r, i ≠ k ∧
          Disjoint (convexHull ℝ (partPoints C f i)) (convexHull ℝ (partPoints C f k)) := by
  have hn : (r - 1) * (1 + 1) = (r - 1) * 2 := by simp
  let C : Fin ((r - 1) * (1 + 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun i => lineWitness r (Fin.cast hn i)
  refine ⟨C, fun f => ?_⟩
  let idx : Fin ((r - 1) * (1 + 1)) → ℕ := fun j => (Fin.cast hn j : ℕ)
  by_cases hempty : ∃ i : Fin r, ∀ j, f j ≠ i
  · obtain ⟨i, hi⟩ := hempty
    have hr0 : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) hr
    have hr1 : 1 < r := Nat.succ_le_iff.mp hr
    obtain ⟨k, hik⟩ : ∃ k : Fin r, i ≠ k := by
      by_cases hi0 : i.1 = 0
      · refine ⟨⟨1, hr1⟩, ?_⟩
        intro h
        exact Nat.one_ne_zero (hi0 ▸ (congrArg Fin.val h).symm)
      · exact ⟨⟨0, hr0⟩, fun h => hi0 (congrArg Fin.val h)⟩
    refine ⟨i, k, hik, ?_⟩
    simp [convexHull_partPoints_empty C f hi]
  · have hnonempty : ∀ i : Fin r, ∃ j, f j = i := by
      intro i
      by_contra hi
      exact hempty ⟨i, fun j hj => hi ⟨j, hj⟩⟩
    have hAllZero : ∃ i : Fin r, ∀ j, f j = i → idx j < r - 1 := by
      by_contra h
      have hEvery : ∀ i : Fin r, ∃ j, f j = i ∧ ¬ idx j < r - 1 := by
        intro i
        by_contra hi
        refine h ⟨i, fun j hj => ?_⟩
        by_contra hlt
        exact hi ⟨j, hj, hlt⟩
      choose g hg using hEvery
      have hinj : Function.Injective g := fun a b hab =>
        (hg a).1.symm.trans (hab ▸ (hg b).1)
      have hcard := Fintype.card_le_of_injective
        (fun i : Fin r =>
          (⟨Fin.cast hn (g i), (hg i).2⟩ :
            {j : Fin ((r - 1) * 2) // ¬ (j : ℕ) < r - 1}))
        (fun a b hab => hinj (Fin.cast_injective hn (Subtype.ext_iff.mp hab)))
      rw [Fintype.card_fin, card_lineWitness_ones hr] at hcard
      omega
    have hAllOne : ∃ i : Fin r, ∀ j, f j = i → ¬ idx j < r - 1 := by
      by_contra h
      have hEvery : ∀ i : Fin r, ∃ j, f j = i ∧ idx j < r - 1 := by
        intro i
        by_contra hi
        refine h ⟨i, fun j hj => ?_⟩
        by_contra hge
        exact hi ⟨j, hj, hge⟩
      choose g hg using hEvery
      have hinj : Function.Injective g := fun a b hab =>
        (hg a).1.symm.trans (hab ▸ (hg b).1)
      have hcard := Fintype.card_le_of_injective
        (fun i : Fin r =>
          (⟨Fin.cast hn (g i), (hg i).2⟩ :
            {j : Fin ((r - 1) * 2) // (j : ℕ) < r - 1}))
        (fun a b hab => hinj (Fin.cast_injective hn (Subtype.ext_iff.mp hab)))
      rw [Fintype.card_fin, card_lineWitness_zeros hr] at hcard
      omega
    obtain ⟨i0, hi0⟩ := hAllZero
    obtain ⟨i1, hi1⟩ := hAllOne
    have hi01 : i0 ≠ i1 := by
      intro h
      obtain ⟨j, hj⟩ := hnonempty i0
      by_cases hj0 : idx j < r - 1
      · exact hi1 j (h ▸ hj) hj0
      · exact hj0 (hi0 j hj)
    refine ⟨i0, i1, hi01, ?_⟩
    have hpart0 : partPoints C f i0 = {0} := by
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        change lineWitness r (Fin.cast hn j) ∈ ({0} : Set _)
        rw [lineWitness, ite_eq_left (hi0 j hj)]
        simp
      · intro hx
        obtain ⟨j, hj⟩ := hnonempty i0
        refine ⟨j, hj, ?_⟩
        change lineWitness r (Fin.cast hn j) = x
        rw [lineWitness, ite_eq_left (hi0 j hj)]
        exact (Set.mem_singleton_iff.1 hx).symm
    have hpart1 : partPoints C f i1 = {EuclideanSpace.single 0 1} := by
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        change lineWitness r (Fin.cast hn j) ∈ ({EuclideanSpace.single 0 1} : Set _)
        rw [lineWitness, ite_eq_right (hi1 j hj)]
        simp
      · intro hx
        obtain ⟨j, hj⟩ := hnonempty i1
        refine ⟨j, hj, ?_⟩
        change lineWitness r (Fin.cast hn j) = x
        rw [lineWitness, ite_eq_right (hi1 j hj)]
        exact (Set.mem_singleton_iff.1 hx).symm
    rw [hpart0, hpart1, convexHull_singleton, convexHull_singleton]
    refine Set.disjoint_left.2 ?_
    intro x hx0 hx1
    have hx0' : x = 0 := hx0
    have hx1' : x = EuclideanSpace.single 0 1 := hx1
    have : (0 : ℝ) = 1 := by
      simpa [hx0', hx1'] using
        congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) (hx0'.symm.trans hx1')
    exact zero_ne_one this

end ReayRelaxedTverbergConjecture
