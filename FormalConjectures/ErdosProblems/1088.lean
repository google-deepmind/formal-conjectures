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
# Erdős Problem 1088

*Reference:* [erdosproblems.com/1088](https://www.erdosproblems.com/1088)
-/

@[expose] public section

open Filter
open scoped EuclideanGeometry

namespace Erdos1088

variable {d : ℕ}

/-- A finite set of points has all pairwise distances distinct. -/
def PairwiseDistancesDistinct (A : Finset (ℝ^d)) : Prop :=
  distinctDistances A = Nat.choose A.card 2

/-- The finite set `S` contains an `n`-point subset with all pairwise distances distinct. -/
def HasSubsetWithDistinctDistances (n : ℕ) (S : Finset (ℝ^d)) : Prop :=
  ∃ A : Finset (ℝ^d), A ⊆ S ∧ A.card = n ∧ PairwiseDistancesDistinct A

/--
The set of cardinalities `m` such that every `m`-point subset of `ℝ^d` contains an `n`-point
subset with all pairwise distances distinct.
-/
def cardSet (d n : ℕ) : Set ℕ :=
  { m | n ≤ m ∧ ∀ S : Finset (ℝ^d), S.card = m → HasSubsetWithDistinctDistances n S }

/--
The least `m` such that every `m`-point subset of `ℝ^d` contains an `n`-point subset with all
pairwise distances distinct.
-/
noncomputable def f (d n : ℕ) : ℕ := sInf (cardSet d n)

@[category API, AMS 51]
private lemma pairwiseDistancesDistinct_iff {d : ℕ} (A : Finset (ℝ^d)) :
    PairwiseDistancesDistinct A ↔
      ∀ a₁ ∈ A, ∀ b₁ ∈ A, ∀ a₂ ∈ A, ∀ b₂ ∈ A,
        a₁ ≠ b₁ → a₂ ≠ b₂ → dist a₁ b₁ = dist a₂ b₂ →
          (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  classical
  have hge : ∀ r ∈ distanceSet A, 1 ≤ distanceMultiplicity A r := by
    intro r hr
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    have hsub : ({(x, y), (y, x)} : Finset (ℝ^d × ℝ^d)) ⊆
        A.offDiag.filter (fun p => dist p.1 p.2 = dist x y) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hxy, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hy, hx, hne.symm⟩, dist_comm y x⟩
    have hcard : 2 ≤ (A.offDiag.filter (fun p => dist p.1 p.2 = dist x y)).card := by
      have h2 : ({(x, y), (y, x)} : Finset (ℝ^d × ℝ^d)).card = 2 :=
        Finset.card_pair (by intro h; exact hne (Prod.ext_iff.mp h).1)
      exact h2 ▸ Finset.card_le_card hsub
    exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by simpa using hcard)
  have hsum := sum_distanceMultiplicity A
  constructor
  · intro hA a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne₁ hne₂ hdist
    have hmem : dist a₁ b₁ ∈ distanceSet A :=
      Finset.mem_image.mpr ⟨(a₁, b₁), Finset.mem_offDiag.mpr ⟨ha₁, hb₁, hne₁⟩, rfl⟩
    have hmul_eq : ∀ r ∈ distanceSet A, distanceMultiplicity A r = 1 := by
      have hle : ∑ r ∈ distanceSet A, 1 = ∑ r ∈ distanceSet A, distanceMultiplicity A r := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, hsum]
        exact hA
      intro r hr
      by_contra hne
      have hgt : 1 < distanceMultiplicity A r := lt_of_le_of_ne (hge r hr) (Ne.symm hne)
      have hlt : ∑ s ∈ distanceSet A, 1 < ∑ s ∈ distanceSet A, distanceMultiplicity A s :=
        Finset.sum_lt_sum (fun s hs => hge s hs) ⟨r, hr, hgt⟩
      exact hlt.ne hle
    have hmul1 : distanceMultiplicity A (dist a₁ b₁) = 1 := hmul_eq _ hmem
    have heven := even_card_offDiag_filter_dist_eq A (dist a₁ b₁)
    have hcard2 : (A.offDiag.filter (fun p => dist p.1 p.2 = dist a₁ b₁)).card = 2 := by
      obtain ⟨k, hk⟩ := heven
      unfold distanceMultiplicity at hmul1
      omega
    have hsub : ({(a₁, b₁), (b₁, a₁)} : Finset (ℝ^d × ℝ^d)) ⊆
        A.offDiag.filter (fun p => dist p.1 p.2 = dist a₁ b₁) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha₁, hb₁, hne₁⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb₁, ha₁, hne₁.symm⟩, dist_comm b₁ a₁⟩
    have heq : ({(a₁, b₁), (b₁, a₁)} : Finset (ℝ^d × ℝ^d)) =
        A.offDiag.filter (fun p => dist p.1 p.2 = dist a₁ b₁) :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [hcard2, Finset.card_pair (by intro h; exact hne₁ (Prod.ext_iff.mp h).1)])
    have hmem2 : (a₂, b₂) ∈ ({(a₁, b₁), (b₁, a₁)} : Finset (ℝ^d × ℝ^d)) := by
      rw [heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha₂, hb₂, hne₂⟩, hdist.symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem2
    rcases hmem2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  · intro huniq
    have hmul_eq : ∀ r ∈ distanceSet A, distanceMultiplicity A r = 1 := by
      intro r hr
      obtain ⟨⟨a₁, b₁⟩, hab₁, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨ha₁, hb₁, hne₁⟩ := Finset.mem_offDiag.mp hab₁
      have hset : A.offDiag.filter (fun p => dist p.1 p.2 = dist a₁ b₁) = {(a₁, b₁), (b₁, a₁)} := by
        ext ⟨a₂, b₂⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha₂, hb₂, hne₂⟩, hdist⟩
          rcases huniq a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne₁ hne₂ hdist.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · subst h1 h2
            exact ⟨⟨ha₁, hb₁, hne₁⟩, rfl⟩
          · subst h1 h2
            exact ⟨⟨hb₁, ha₁, hne₁.symm⟩, dist_comm _ _⟩
      unfold distanceMultiplicity
      rw [hset, Finset.card_pair (by intro h; exact hne₁ (Prod.ext_iff.mp h).1)]
    unfold PairwiseDistancesDistinct distinctDistances
    rw [← hsum, Finset.sum_congr rfl hmul_eq, Finset.sum_const, smul_eq_mul, mul_one]

@[category API, AMS 51]
private lemma pairwiseDistancesDistinct_subset {d : ℕ} {A B : Finset (ℝ^d)}
    (hAB : A ⊆ B) (hB : PairwiseDistancesDistinct B) : PairwiseDistancesDistinct A := by
  rw [pairwiseDistancesDistinct_iff] at hB ⊢
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂
  exact hB a₁ (hAB ha₁) b₁ (hAB hb₁) a₂ (hAB ha₂) b₂ (hAB hb₂)

@[category API, AMS 51]
private lemma pairwiseDistancesDistinct_empty (d : ℕ) :
    PairwiseDistancesDistinct (∅ : Finset (ℝ^d)) := by
  rw [pairwiseDistancesDistinct_iff]
  intro a₁ ha₁
  exact (Finset.notMem_empty a₁ ha₁).elim

@[category API, AMS 51]
private lemma pairwiseDistancesDistinct_insert {d : ℕ} {A : Finset (ℝ^d)} {y : ℝ^d}
    (hA : PairwiseDistancesDistinct A)
    (h1 : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → dist y u ≠ dist y v)
    (h2 : ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, v ≠ w → dist y u ≠ dist v w) :
    PairwiseDistancesDistinct (insert y A) := by
  rw [pairwiseDistancesDistinct_iff] at hA ⊢
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne₁ hne₂ hdist
  simp only [Finset.mem_insert] at ha₁ hb₁ ha₂ hb₂
  rcases ha₁ with rfl | ha₁ <;> rcases hb₁ with rfl | hb₁
  · exact (hne₁ rfl).elim
  · rcases ha₂ with rfl | ha₂ <;> rcases hb₂ with rfl | hb₂
    · exact (hne₂ rfl).elim
    · by_contra h
      have hneq : b₁ ≠ b₂ := fun heq => h (Or.inl ⟨rfl, heq⟩)
      exact h1 b₁ hb₁ b₂ hb₂ hneq hdist
    · by_contra h
      have hneq : b₁ ≠ a₂ := fun heq => h (Or.inr ⟨rfl, heq⟩)
      exact h1 b₁ hb₁ a₂ ha₂ hneq (hdist.trans (dist_comm _ _))
    · exact (h2 b₁ hb₁ a₂ ha₂ b₂ hb₂ hne₂ hdist).elim
  · rcases ha₂ with rfl | ha₂ <;> rcases hb₂ with rfl | hb₂
    · exact (hne₂ rfl).elim
    · by_contra h
      have hneq : a₁ ≠ b₂ := fun heq => h (Or.inr ⟨heq, rfl⟩)
      exact h1 a₁ ha₁ b₂ hb₂ hneq ((dist_comm _ _).trans hdist)
    · by_contra h
      have hneq : a₁ ≠ a₂ := fun heq => h (Or.inl ⟨heq, rfl⟩)
      exact h1 a₁ ha₁ a₂ ha₂ hneq ((dist_comm _ _).trans (hdist.trans (dist_comm _ _)))
    · exact (h2 a₁ ha₁ a₂ ha₂ b₂ hb₂ hne₂ ((dist_comm _ _).trans hdist)).elim
  · rcases ha₂ with rfl | ha₂ <;> rcases hb₂ with rfl | hb₂
    · exact (hne₂ rfl).elim
    · exact (h2 b₂ hb₂ a₁ ha₁ b₁ hb₁ hne₁ hdist.symm).elim
    · exact (h2 a₂ ha₂ a₁ ha₁ b₁ hb₁ hne₁ ((dist_comm _ _).trans hdist.symm)).elim
    · exact hA a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne₁ hne₂ hdist

@[category API, AMS 51]
private lemma hasSubset_mono {d n k : ℕ} {S : Finset (ℝ^d)} (hkn : k ≤ n)
    (h : HasSubsetWithDistinctDistances n S) : HasSubsetWithDistinctDistances k S := by
  obtain ⟨A, hAS, hAcard, hAdist⟩ := h
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq (hAcard ▸ hkn)
  exact ⟨B, hBA.trans hAS, hBcard, pairwiseDistancesDistinct_subset hBA hAdist⟩

@[category API, AMS 51]
private lemma hasSubset_of_subset {d n : ℕ} {T S : Finset (ℝ^d)} (hTS : T ⊆ S)
    (hT : HasSubsetWithDistinctDistances n T) : HasSubsetWithDistinctDistances n S := by
  obtain ⟨A, hAT, hAcard, hAdist⟩ := hT
  exact ⟨A, hAT.trans hTS, hAcard, hAdist⟩

@[category API, AMS 51]
private lemma norm_sub_sq_diff {d : ℕ} (y a b : ℝ^d) :
    ‖y - a‖ ^ 2 - ‖y - b‖ ^ 2 = 2 * @inner ℝ _ _ y (b - a) + (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
  rw [norm_sub_sq_real y a, norm_sub_sq_real y b, inner_sub_right]
  ring

@[category API, AMS 51]
private lemma inner_eq_of_dist_eq_dist {d : ℕ} {y u v : ℝ^d} (h : dist y u = dist y v) :
    @inner ℝ _ _ y (u - v) = (‖u‖ ^ 2 - ‖v‖ ^ 2) / 2 := by
  have hsq : ‖y - u‖ ^ 2 = ‖y - v‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, h]
  have hdiff := norm_sub_sq_diff y v u
  linarith

@[category API, AMS 51]
private lemma inner_eq_of_dist_eq_sphere {d : ℕ} {y a u : ℝ^d} {r s : ℝ}
    (ha : dist y a = r) (hu : dist y u = s) :
    @inner ℝ _ _ y (u - a) = (‖u‖ ^ 2 - ‖a‖ ^ 2 + r ^ 2 - s ^ 2) / 2 := by
  have h1 : ‖y - a‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, ha]
  have h2 : ‖y - u‖ ^ 2 = s ^ 2 := by rw [← dist_eq_norm, hu]
  have hdiff := norm_sub_sq_diff y a u
  linarith

@[category API, AMS 51]
private lemma hyperplane_hasSubset {d n H : ℕ}
    (hH : ∀ U : Finset (ℝ^d), H ≤ U.card → HasSubsetWithDistinctDistances n U)
    {v : ℝ^(d + 1)} (hv : v ≠ 0) (c : ℝ) {T : Finset (ℝ^(d + 1))}
    (hTcard : H ≤ T.card) (hT : ∀ y ∈ T, @inner ℝ _ _ y v = c) :
    HasSubsetWithDistinctDistances n T := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · have hH0 : H = 0 := Nat.eq_zero_of_le_zero (by simpa using hTcard)
    obtain ⟨A, hAsub, hAcard, _⟩ := hH ∅ (by simp [hH0])
    have hn0 : n = 0 := by
      rw [Finset.subset_empty.mp hAsub, Finset.card_empty] at hAcard
      exact hAcard.symm
    subst hn0
    exact ⟨∅, Finset.empty_subset _, rfl, pairwiseDistancesDistinct_empty (d + 1)⟩
  · let K : Submodule ℝ (ℝ^(d + 1)) := (ℝ ∙ v)ᗮ
    have hdim : Module.finrank ℝ K = d := by
      have hadd : Module.finrank ℝ (ℝ ∙ v) + Module.finrank ℝ K =
          Module.finrank ℝ (ℝ^(d + 1)) := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
      have hspan : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv
      have htot : Module.finrank ℝ (ℝ^(d + 1)) = d + 1 := finrank_euclideanSpace_fin
      omega
    let b : OrthonormalBasis (Fin d) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hdim)
    have hmemK : ∀ y ∈ T, y - y₀ ∈ K := by
      intro y hy
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_left, hT y hy, hT y₀ hy₀, sub_self]
    let φ : ℝ^(d + 1) → ℝ^d := fun y =>
      if h : y - y₀ ∈ K then b.repr ⟨y - y₀, h⟩ else 0
    have hdist_eq : ∀ x ∈ T, ∀ y ∈ T, dist (φ x) (φ y) = dist x y := by
      intro x hx y hy
      simp only [φ, dif_pos (hmemK x hx), dif_pos (hmemK y hy)]
      rw [b.repr.isometry.dist_eq]
      change dist (x - y₀) (y - y₀) = dist x y
      exact dist_sub_right x y y₀
    have hinj : Set.InjOn φ T := by
      intro x hx y hy hxy
      have hd0 : dist x y = 0 := by
        rw [← hdist_eq x hx y hy, hxy, dist_self]
      exact dist_eq_zero.mp hd0
    have hUcard : H ≤ (T.image φ).card := by
      rw [Finset.card_image_of_injOn hinj]
      exact hTcard
    obtain ⟨B, hBU, hBcard, hBdist⟩ := hH (T.image φ) hUcard
    let A := T.filter (fun x => φ x ∈ B)
    have hAT : A ⊆ T := Finset.filter_subset _ _
    have hAimg : A.image φ = B := by
      ext z
      simp only [A, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxB⟩, rfl⟩
        exact hxB
      · intro hzB
        obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp (hBU hzB)
        exact ⟨x, ⟨hxT, hzB⟩, rfl⟩
    have hAcard : A.card = n := by
      have h := Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hAT))
      rw [hAimg, hBcard] at h
      exact h.symm
    have hAdist : PairwiseDistancesDistinct A := by
      rw [pairwiseDistancesDistinct_iff] at hBdist ⊢
      intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne₁ hne₂ hd
      have hmemB : ∀ x ∈ A, φ x ∈ B := fun x hx => (Finset.mem_filter.mp hx).2
      have hd' : dist (φ a₁) (φ b₁) = dist (φ a₂) (φ b₂) := by
        rw [hdist_eq a₁ (hAT ha₁) b₁ (hAT hb₁), hdist_eq a₂ (hAT ha₂) b₂ (hAT hb₂), hd]
      have hne₁' : φ a₁ ≠ φ b₁ := fun h => hne₁ (hinj (hAT ha₁) (hAT hb₁) h)
      have hne₂' : φ a₂ ≠ φ b₂ := fun h => hne₂ (hinj (hAT ha₂) (hAT hb₂) h)
      rcases hBdist (φ a₁) (hmemB a₁ ha₁) (φ b₁) (hmemB b₁ hb₁)
          (φ a₂) (hmemB a₂ ha₂) (φ b₂) (hmemB b₂ hb₂) hne₁' hne₂' hd' with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hinj (hAT ha₁) (hAT ha₂) h1, hinj (hAT hb₁) (hAT hb₂) h2⟩
      · exact Or.inr ⟨hinj (hAT ha₁) (hAT hb₂) h1, hinj (hAT hb₁) (hAT ha₂) h2⟩
    exact ⟨A, hAT, hAcard, hAdist⟩

@[category API, AMS 51]
private lemma exists_bound_sphere {d n H : ℕ}
    (hH : ∀ U : Finset (ℝ^d), H ≤ U.card → HasSubsetWithDistinctDistances n U) :
    ∀ k ≤ n, ∃ B : ℕ, ∀ (a : ℝ^(d + 1)) (r : ℝ), 0 < r →
      ∀ T : Finset (ℝ^(d + 1)), B ≤ T.card → (∀ y ∈ T, dist y a = r) →
        HasSubsetWithDistinctDistances k T := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨0, fun _ _ _ T _ _ => ⟨∅, Finset.empty_subset T, rfl, pairwiseDistancesDistinct_empty _⟩⟩
  | succ k ih =>
    intro hkn
    obtain ⟨Bk, hBk⟩ := ih (Nat.le_of_succ_le hkn)
    refine ⟨max Bk (k + (k * k + k * k * k) * H + 1), ?_⟩
    intro a r hr T hTcard hTsph
    obtain ⟨A, hAT, hAcard, hAdist⟩ :=
      hBk a r hr T (le_trans (le_max_left _ _) hTcard) hTsph
    by_cases hgood : ∃ y ∈ T \ A, PairwiseDistancesDistinct (insert y A)
    · obtain ⟨y, hy, hdist⟩ := hgood
      have hyT : y ∈ T := (Finset.mem_sdiff.mp hy).1
      have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
      exact ⟨insert y A, Finset.insert_subset_iff.mpr ⟨hyT, hAT⟩,
        by rw [Finset.card_insert_of_notMem hyA, hAcard], hdist⟩
    · push Not at hgood
      let R := T \ A
      let P1 := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
      let P2 := (A ×ˢ (A ×ˢ A)).filter (fun q => q.2.1 ≠ q.2.2)
      let F1 : (ℝ^(d + 1) × ℝ^(d + 1)) → Finset (ℝ^(d + 1)) := fun p =>
        R.filter (fun y => @inner ℝ _ _ y (p.1 - p.2) = (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) / 2)
      let F2 : (ℝ^(d + 1) × (ℝ^(d + 1) × ℝ^(d + 1))) → Finset (ℝ^(d + 1)) := fun q =>
        R.filter (fun y => @inner ℝ _ _ y (q.1 - a) =
          (‖q.1‖ ^ 2 - ‖a‖ ^ 2 + r ^ 2 - dist q.2.1 q.2.2 ^ 2) / 2)
      have hcover : R ⊆ P1.biUnion F1 ∪ P2.biUnion F2 := by
        intro y hy
        have hyT : y ∈ T := (Finset.mem_sdiff.mp hy).1
        have hbad : ¬ PairwiseDistancesDistinct (insert y A) := hgood y hy
        by_contra hnot
        apply hbad
        refine pairwiseDistancesDistinct_insert hAdist ?_ ?_
        · intro u hu v hv huv hdist
          apply hnot
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(u, v), ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
          · exact Finset.mem_filter.mpr ⟨hy, inner_eq_of_dist_eq_dist hdist⟩
        · intro u hu v hv w hw hvw hdist
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, (v, w)), ?_, ?_⟩)
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, hw⟩⟩, hvw⟩
          · exact Finset.mem_filter.mpr
              ⟨hy, inner_eq_of_dist_eq_sphere (hTsph y hyT) hdist⟩
      by_cases h1 : ∃ p ∈ P1, H ≤ (F1 p).card
      · obtain ⟨p, hp, hcard⟩ := h1
        have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
        have hsub : F1 p ⊆ T := (Finset.filter_subset _ _).trans Finset.sdiff_subset
        have hres := hyperplane_hasSubset hH hne _ hcard (fun y hy => (Finset.mem_filter.mp hy).2)
        exact hasSubset_of_subset hsub (hasSubset_mono hkn hres)
      · by_cases h2 : ∃ q ∈ P2, H ≤ (F2 q).card
        · obtain ⟨q, hq, hcard⟩ := h2
          have hq1A : q.1 ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
          have hq1a : q.1 ≠ a := by
            intro heq
            have hd := hTsph q.1 (hAT hq1A)
            rw [heq, dist_self] at hd
            linarith
          have hne : q.1 - a ≠ 0 := sub_ne_zero.mpr hq1a
          have hsub : F2 q ⊆ T := (Finset.filter_subset _ _).trans Finset.sdiff_subset
          have hres := hyperplane_hasSubset hH hne _ hcard (fun y hy => (Finset.mem_filter.mp hy).2)
          exact hasSubset_of_subset hsub (hasSubset_mono hkn hres)
        · push Not at h1 h2
          have hRcard : (k * k + k * k * k) * H + 1 ≤ R.card := by
            have hle : k + (k * k + k * k * k) * H + 1 ≤ T.card :=
              le_trans (le_max_right _ _) hTcard
            have hsdiff : R.card = T.card - A.card := Finset.card_sdiff_of_subset hAT
            omega
          have hP1card : P1.card ≤ k * k := by
            calc P1.card ≤ (A ×ˢ A).card := Finset.card_filter_le _ _
              _ = k * k := by rw [Finset.card_product, hAcard]
          have hP2card : P2.card ≤ k * k * k := by
            calc P2.card ≤ (A ×ˢ (A ×ˢ A)).card := Finset.card_filter_le _ _
              _ = k * (k * k) := by rw [Finset.card_product, Finset.card_product, hAcard]
              _ = k * k * k := by ring
          have hU1 : (P1.biUnion F1).card ≤ P1.card * H := by
            calc (P1.biUnion F1).card
                ≤ ∑ p ∈ P1, (F1 p).card := Finset.card_biUnion_le
              _ ≤ ∑ _p ∈ P1, H := Finset.sum_le_sum (fun p hp => Nat.le_of_lt (h1 p hp))
              _ = P1.card * H := by simp
          have hU2 : (P2.biUnion F2).card ≤ P2.card * H := by
            calc (P2.biUnion F2).card
                ≤ ∑ q ∈ P2, (F2 q).card := Finset.card_biUnion_le
              _ ≤ ∑ _q ∈ P2, H := Finset.sum_le_sum (fun q hq => Nat.le_of_lt (h2 q hq))
              _ = P2.card * H := by simp
          have hRle : R.card ≤ (k * k + k * k * k) * H := by
            calc R.card
                ≤ (P1.biUnion F1 ∪ P2.biUnion F2).card := Finset.card_le_card hcover
              _ ≤ (P1.biUnion F1).card + (P2.biUnion F2).card := Finset.card_union_le _ _
              _ ≤ P1.card * H + P2.card * H := Nat.add_le_add hU1 hU2
              _ ≤ (k * k) * H + (k * k * k) * H :=
                Nat.add_le_add (Nat.mul_le_mul_right H hP1card) (Nat.mul_le_mul_right H hP2card)
              _ = (k * k + k * k * k) * H := by ring
          omega

@[category API, AMS 51]
private lemma exists_bound_space (d n : ℕ) :
    ∃ B : ℕ, ∀ S : Finset (ℝ^d), B ≤ S.card → HasSubsetWithDistinctDistances n S := by
  classical
  induction d with
  | zero =>
    rcases n with _ | _ | n
    · exact ⟨0, fun S _ => ⟨∅, Finset.empty_subset S, rfl, pairwiseDistancesDistinct_empty 0⟩⟩
    · refine ⟨1, fun S hS => ?_⟩
      obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hS
      refine ⟨A, hAS, hAcard, ?_⟩
      rw [pairwiseDistancesDistinct_iff]
      intro a₁ _ b₁ _ _ _ _ _ hne₁
      exact (hne₁ (Subsingleton.elim a₁ b₁)).elim
    · refine ⟨2, fun S hS => ?_⟩
      have hle : S.card ≤ 1 := Finset.card_le_one_iff.mpr (fun _ _ => Subsingleton.elim _ _)
      omega
  | succ d ihd =>
    obtain ⟨H, hH⟩ := ihd
    obtain ⟨Bsph, hBsph⟩ := exists_bound_sphere hH n le_rfl
    suffices hstep : ∀ k ≤ n, ∃ B : ℕ,
        ∀ S : Finset (ℝ^(d + 1)), B ≤ S.card → HasSubsetWithDistinctDistances k S from
      hstep n le_rfl
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, fun S _ => ⟨∅, Finset.empty_subset S, rfl, pairwiseDistancesDistinct_empty _⟩⟩
    | succ k ihk =>
      intro hkn
      obtain ⟨Bk, hBk⟩ := ihk (Nat.le_of_succ_le hkn)
      refine ⟨max Bk (k + (k * k * H + k * k * k * Bsph) + 1), ?_⟩
      intro S hScard
      obtain ⟨A, hAS, hAcard, hAdist⟩ := hBk S (le_trans (le_max_left _ _) hScard)
      by_cases hgood : ∃ y ∈ S \ A, PairwiseDistancesDistinct (insert y A)
      · obtain ⟨y, hy, hdist⟩ := hgood
        have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
        have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
        exact ⟨insert y A, Finset.insert_subset_iff.mpr ⟨hyS, hAS⟩,
          by rw [Finset.card_insert_of_notMem hyA, hAcard], hdist⟩
      · push Not at hgood
        let R := S \ A
        let P1 := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
        let P2 := (A ×ˢ (A ×ˢ A)).filter (fun q => q.2.1 ≠ q.2.2)
        let F1 : (ℝ^(d + 1) × ℝ^(d + 1)) → Finset (ℝ^(d + 1)) := fun p =>
          R.filter (fun y => @inner ℝ _ _ y (p.1 - p.2) = (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) / 2)
        let F2 : (ℝ^(d + 1) × (ℝ^(d + 1) × ℝ^(d + 1))) → Finset (ℝ^(d + 1)) := fun q =>
          R.filter (fun y => dist y q.1 = dist q.2.1 q.2.2)
        have hcover : R ⊆ P1.biUnion F1 ∪ P2.biUnion F2 := by
          intro y hy
          have hbad : ¬ PairwiseDistancesDistinct (insert y A) := hgood y hy
          by_contra hnot
          apply hbad
          refine pairwiseDistancesDistinct_insert hAdist ?_ ?_
          · intro u hu v hv huv hdist
            apply hnot
            refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(u, v), ?_, ?_⟩)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
            · exact Finset.mem_filter.mpr ⟨hy, inner_eq_of_dist_eq_dist hdist⟩
          · intro u hu v hv w hw hvw hdist
            apply hnot
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, (v, w)), ?_, ?_⟩)
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, hw⟩⟩, hvw⟩
            · exact Finset.mem_filter.mpr ⟨hy, hdist⟩
        by_cases h1 : ∃ p ∈ P1, H ≤ (F1 p).card
        · obtain ⟨p, hp, hcard⟩ := h1
          have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
          have hsub : F1 p ⊆ S := (Finset.filter_subset _ _).trans Finset.sdiff_subset
          have hres := hyperplane_hasSubset hH hne _ hcard
            (fun y hy => (Finset.mem_filter.mp hy).2)
          exact hasSubset_of_subset hsub (hasSubset_mono hkn hres)
        · by_cases h2 : ∃ q ∈ P2, Bsph ≤ (F2 q).card
          · obtain ⟨q, hq, hcard⟩ := h2
            have hpos : 0 < dist q.2.1 q.2.2 := dist_pos.mpr (Finset.mem_filter.mp hq).2
            have hsub : F2 q ⊆ S := (Finset.filter_subset _ _).trans Finset.sdiff_subset
            have hres := hBsph q.1 (dist q.2.1 q.2.2) hpos (F2 q) hcard
              (fun y hy => (Finset.mem_filter.mp hy).2)
            exact hasSubset_of_subset hsub (hasSubset_mono hkn hres)
          · push Not at h1 h2
            have hRcard : (k * k * H + k * k * k * Bsph) + 1 ≤ R.card := by
              have hle : k + (k * k * H + k * k * k * Bsph) + 1 ≤ S.card :=
                le_trans (le_max_right _ _) hScard
              have hsdiff : R.card = S.card - A.card := Finset.card_sdiff_of_subset hAS
              omega
            have hP1card : P1.card ≤ k * k := by
              calc P1.card ≤ (A ×ˢ A).card := Finset.card_filter_le _ _
                _ = k * k := by rw [Finset.card_product, hAcard]
            have hP2card : P2.card ≤ k * k * k := by
              calc P2.card ≤ (A ×ˢ (A ×ˢ A)).card := Finset.card_filter_le _ _
                _ = k * (k * k) := by rw [Finset.card_product, Finset.card_product, hAcard]
                _ = k * k * k := by ring
            have hU1 : (P1.biUnion F1).card ≤ P1.card * H := by
              calc (P1.biUnion F1).card
                  ≤ ∑ p ∈ P1, (F1 p).card := Finset.card_biUnion_le
                _ ≤ ∑ _p ∈ P1, H := Finset.sum_le_sum (fun p hp => Nat.le_of_lt (h1 p hp))
                _ = P1.card * H := by simp
            have hU2 : (P2.biUnion F2).card ≤ P2.card * Bsph := by
              calc (P2.biUnion F2).card
                  ≤ ∑ q ∈ P2, (F2 q).card := Finset.card_biUnion_le
                _ ≤ ∑ _q ∈ P2, Bsph := Finset.sum_le_sum (fun q hq => Nat.le_of_lt (h2 q hq))
                _ = P2.card * Bsph := by simp
            have hRle : R.card ≤ k * k * H + k * k * k * Bsph := by
              calc R.card
                  ≤ (P1.biUnion F1 ∪ P2.biUnion F2).card := Finset.card_le_card hcover
                _ ≤ (P1.biUnion F1).card + (P2.biUnion F2).card := Finset.card_union_le _ _
                _ ≤ P1.card * H + P2.card * Bsph := Nat.add_le_add hU1 hU2
                _ ≤ (k * k) * H + (k * k * k) * Bsph :=
                  Nat.add_le_add (Nat.mul_le_mul_right H hP1card)
                    (Nat.mul_le_mul_right Bsph hP2card)
            omega

/-- `f d n` is the least cardinality with the required distinct-distance property. -/
@[category API, AMS 51]
theorem f_isLeast (d n : ℕ) : IsLeast (cardSet d n) (f d n) := by
  obtain ⟨B, hB⟩ := exists_bound_space d n
  have hne : (cardSet d n).Nonempty :=
    ⟨max n B, le_max_left n B, fun S hS => hB S (hS ▸ le_max_right n B)⟩
  exact ⟨Nat.sInf_mem hne, fun _ hm => Nat.sInf_le hm⟩

/--
Let $f_d(n)$ be the minimal $m$ such that any set of $m$ points in $\mathbb{R}^d$ contains a set of
$n$ points for which any two determined distances are distinct. Erdős Problem 1088 asks to
estimate $f_d(n)$. In particular, is it true that, for every fixed $n \geq 3$,
$$
f_d(n) = 2^{o(d)}
$$
as $d \to \infty$?

The little-$o$ condition is stated after taking the base-$2$ logarithm.
-/
@[category research open, question, AMS 51]
theorem erdos_1088 :
    ∀ n ≥ 3,
      (fun d : ℕ ↦ Real.logb 2 (f d n : ℝ)) =o[atTop] (fun d : ℕ ↦ (d : ℝ)) := by
  sorry

end Erdos1088
