/-
Copyright 2025 The Formal Conjectures Authors.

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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.WellFounded

/-!
# Complete and subcomplete sets

A complete set has all sufficiently large elements among its finite subset sums.
A subcomplete set of natural numbers has an infinite arithmetic progression among those sums.
-/

@[expose] public section

variable {M : Type*} [AddCommMonoid M]

open scoped List

/-- The set of subset sums of a set `A ⊆ M`. -/
def subsetSums (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

/-- If `A ⊆ B`, then `subsetSums A ⊆ subsetSums B`. -/
@[gcongr]
theorem subsetSums_mono {A B : Set M} (h : A ⊆ B) : subsetSums A ⊆ subsetSums B :=
  fun _ ⟨C, hC⟩ => ⟨C, hC.1.trans h, hC.2⟩

/-- The set of subset sums of a sequence `ℕ → M`, where repetition is allowed. -/
def subseqSums' (A : ℕ → M) : Set M :=
  {n | ∃ B : Finset ℕ, n = ∑ i ∈ B, A i}

/-- Zero is a finite subset sum of every set. -/
@[simp]
theorem zero_mem_subsetSums (A : Set M) : 0 ∈ subsetSums A := by
  exact ⟨∅, by simp, by simp⟩

/-- A set of natural numbers is subcomplete if its finite subset sums contain an infinite
arithmetic progression with positive common difference. -/
def IsSubcomplete (A : Set ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, a + k * d ∈ subsetSums A

/-- A superset of a subcomplete set is subcomplete. -/
theorem IsSubcomplete.mono {A B : Set ℕ} (hAB : A ⊆ B) (hA : IsSubcomplete A) :
    IsSubcomplete B := by
  obtain ⟨a, d, hd, hk⟩ := hA
  exact ⟨a, d, hd, fun k ↦ subsetSums_mono hAB (hk k)⟩

/-- A finite set is not subcomplete because its finite subset sums are bounded. -/
theorem not_isSubcomplete_of_finite {A : Set ℕ} (hA : A.Finite) : ¬ IsSubcomplete A := by
  rintro ⟨a, d, hd, hk⟩
  have hbound : ∀ s ∈ subsetSums A, s ≤ ∑ n ∈ hA.toFinset, n := by
    rintro s ⟨B, hB, rfl⟩
    exact Finset.sum_le_sum_of_subset (fun x hx ↦ by simpa using hB hx)
  set S := ∑ n ∈ hA.toFinset, n
  have h1 := hbound _ (hk (S + 1))
  have h2 : S + 1 ≤ (S + 1) * d := Nat.le_mul_of_pos_right _ hd
  omega

/-- The set of all natural numbers is subcomplete. -/
@[simp]
theorem isSubcomplete_univ : IsSubcomplete Set.univ := by
  refine ⟨0, 1, one_pos, fun k ↦ ?_⟩
  exact ⟨{k}, by simp, by simp⟩

/-- The empty set is not subcomplete. -/
@[simp]
theorem not_isSubcomplete_empty : ¬ IsSubcomplete ∅ :=
  not_isSubcomplete_of_finite Set.finite_empty

variable [Preorder M]

/-- A set `A ⊆ M` is complete if every sufficiently large element of `M` is a subset sum of `A`. -/
def IsAddComplete (A : Set M) : Prop :=
  ∀ᶠ k in Filter.atTop, k ∈ subsetSums A

/-- If `A ⊆ B` and `A` is complete, then `B` is also complete. -/
@[gcongr]
theorem IsAddComplete.mono {A B : Set M} (h : A ⊆ B) (ha : IsAddComplete A) : IsAddComplete B := by
  filter_upwards [ha] with x hx
  exact (subsetSums_mono h) hx

namespace IsAddComplete

/-- The admissible thresholds of a set of natural numbers: every integer at or above the
threshold is a finite subset sum of the set. -/
def thresholds (A : Set ℕ) : Set ℕ :=
  {m | ∀ n, m ≤ n → n ∈ subsetSums A}

/-- The least admissible threshold of a set of natural numbers. For an incomplete set this
returns `0`. See `threshold_isLeast` for complete sets. -/
noncomputable def threshold (A : Set ℕ) : ℕ :=
  sInf (thresholds A)

/-- Every natural number at or above an admissible threshold is also an admissible threshold. -/
theorem thresholds_mono {A : Set ℕ} {m m' : ℕ} (hm : m ∈ thresholds A) (h : m ≤ m') :
    m' ∈ thresholds A :=
  fun n hn ↦ hm n (h.trans hn)

/-- The threshold of a complete set is its least admissible threshold. -/
theorem threshold_isLeast {A : Set ℕ} (hA : IsAddComplete A) :
    IsLeast (thresholds A) (threshold A) := by
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp hA
  exact ⟨Nat.sInf_mem ⟨m, hm⟩, fun _ hn ↦ Nat.sInf_le hn⟩

/-- A least admissible threshold equals the threshold of the set. -/
theorem threshold_eq_of_isLeast {A : Set ℕ} {a : ℕ} (h : IsLeast (thresholds A) a) :
    threshold A = a :=
  le_antisymm (Nat.sInf_le h.1) (h.2 (Nat.sInf_mem ⟨a, h.1⟩))

/-- Comparing thresholds of complete sets is equivalent to comparing their least-threshold
witnesses. -/
theorem threshold_descent_iff {A B : Set ℕ} (hA : IsAddComplete A) (hB : IsAddComplete B) :
    threshold B < threshold A ↔
      ∃ a b : ℕ, IsLeast (thresholds A) a ∧ IsLeast (thresholds B) b ∧ b < a := by
  constructor
  · intro h
    exact ⟨_, _, threshold_isLeast hA, threshold_isLeast hB, h⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    rw [threshold_eq_of_isLeast ha, threshold_eq_of_isLeast hb]
    exact hab

/-- The empty set has no admissible threshold, so its threshold has the fallback value `0`. -/
theorem threshold_empty : threshold ∅ = 0 := by
  have h : thresholds (∅ : Set ℕ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro m hm
    obtain ⟨B, hB, hs⟩ := hm (m + 1) (Nat.le_succ m)
    have hB0 : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hB hx
    simp [hB0] at hs
  simp [threshold, h]

end IsAddComplete

/-- A set `A ⊆ M` is complete if every sufficiently large element of `M` is a subset sum of `A`. -/
def IsAddStronglyComplete (A : Set M) : Prop :=
  ∀ ⦃B : Set M⦄, B.Finite → IsAddComplete (A \ B)

/-- A strongly complete set is complete. -/
theorem IsAddStronglyComplete.isAddComplete {A : Set M} (hA : IsAddStronglyComplete A) :
    IsAddComplete A := by simpa using hA Set.finite_empty

/-- If `A ⊆ B` and `A` is strongly complete, then `B` is also strongly complete. -/
theorem IsAddStronglyComplete.mono {A B : Set M} (h : A ⊆ B) (ha : IsAddStronglyComplete A) :
    IsAddStronglyComplete B := fun C hC => (ha hC).mono (by grind)

/-- A sequence `A` is strongly complete if `fun m => A (n + m)` is still complete for all `n`. -/
def IsAddStronglyCompleteNatSeq (A : ℕ → M) : Prop :=
  ∀ n, IsAddComplete (Set.range (fun m => A (n + m)))

/-- A strongly complete sequence is complete. -/
theorem IsAddStronglyCompleteNatSeq.isAddComplete {A : ℕ → M}
    (hA : IsAddStronglyCompleteNatSeq A) :
    IsAddComplete (Set.range A) := by simpa using hA 0

open scoped Classical in
/-- If the range of a sequence `A` is strongly complete, then `A` is strongly complete. -/
theorem IsAddStronglyCompleteNatSeq.of_isAddStronglyComplete {A : ℕ → M}
    (h : IsAddStronglyComplete (.range A)) : IsAddStronglyCompleteNatSeq A :=
  fun n => (h (Finset.finite_toSet _)).mono (A := .range A \ ((Finset.range n).image A))
    (fun _ ⟨⟨y, hy⟩, q⟩ => ⟨y - n, by grind⟩)

/-- If `A` is strongly complete and the preimage of each element is finite, then the range of `A`
is strongly complete. -/
theorem IsAddStronglyCompleteNatSeq.isAddStronglyComplete {A : ℕ → M}
    (h : IsAddStronglyCompleteNatSeq A) (hA : ∀ m, (A ⁻¹' {m}).Finite) :
    IsAddStronglyComplete (.range A) := by
  refine fun B hB => ?_
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range (hB.preimage' (fun b _ => hA b)).toFinset
  rw [Set.Finite.toFinset_subset, Finset.coe_range] at hn
  refine (h (n + 1)).mono ?_
  refine fun x ⟨y, hy⟩ => ⟨⟨n + 1 + y, hy⟩, fun hx => ?_⟩
  have : n + 1 + y ∈ Set.Iio n := by grind
  grind

/-- A sequence `A` is complete if every sufficiently large element of `M` is a sum of
(not necessarily distinct) terms of `A`. -/
def IsAddCompleteNatSeq' (A : ℕ → M) : Prop :=
  ∀ᶠ k in Filter.atTop, k ∈ subseqSums' A

/-! ### Sequences whose partial sums are dominated by the next term

If `A : ℕ → ℕ` is strictly increasing from index `n₀` on and `A 0 + ⋯ + A (m - 1) ≤ A (m + 1)`
for `m ≥ n₀`, then removing infinitely many terms from `A` destroys completeness. This is the
argument of Graham [Gr64d] for the sequence `n ↦ fib n - (-1) ^ n`: once three terms
`A m₁ < A m₂ < A m` are removed, the remaining terms below `A (m + 1)` sum to at most
`A (m + 1) - 2`, so `A (m + 1) - 1` is not a sum of distinct remaining terms. -/

/-- Let `A : ℕ → ℕ` be strictly increasing from index `n₀` on, with
`A 0 + ⋯ + A (m - 1) ≤ A (m + 1)` for all `m ≥ n₀`. Then `Set.range A \ B` is not complete for
any infinite `B ⊆ Set.range A`. -/
theorem not_isAddComplete_range_diff_of_sum_range_le {A : ℕ → ℕ} {n₀ : ℕ}
    (hA : StrictMono fun k => A (n₀ + k))
    (hsum : ∀ m, n₀ ≤ m → ∑ i ∈ Finset.range m, A i ≤ A (m + 1))
    {B : Set ℕ} (hB : B ⊆ Set.range A) (hB' : B.Infinite) :
    ¬ IsAddComplete (Set.range A \ B) := by
  -- Infinitely many indices `m` have `A m ∈ B`.
  have hpre : (A ⁻¹' B).Infinite := by
    intro hfin
    refine hB' <| (hfin.image A).subset fun b hb => ?_
    obtain ⟨m, rfl⟩ := hB hb
    exact ⟨m, hb, rfl⟩
  -- `A` grows at least linearly from `n₀` on.
  have hlin : ∀ k, n₀ ≤ k → k - n₀ ≤ A k := fun k hk => by
    have := hA.id_le (k - n₀)
    rwa [show n₀ + (k - n₀) = k by omega] at this
  have hlt : ∀ i j, n₀ ≤ i → n₀ ≤ j → (A i < A j ↔ i < j) := by
    intro i j hi hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [hA.lt_iff_lt]
    omega
  rw [IsAddComplete, Filter.not_eventually, Filter.frequently_atTop]
  intro N
  -- Three removed indices `n₀ < m₁ < m₂ < m`, with `m₁` large.
  obtain ⟨m₁, hm₁B, hm₁⟩ := hpre.exists_gt (n₀ + N)
  obtain ⟨m₂, hm₂B, hm₂⟩ := hpre.exists_gt m₁
  obtain ⟨m, hmB, hm⟩ := hpre.exists_gt m₂
  have hAm₁ := hlin m₁ (by omega)
  have hAm₂ := hlin m₂ (by omega)
  have hAm := hlin (m + 1) (by omega)
  refine ⟨A (m + 1) - 1, by omega, ?_⟩
  rintro ⟨C, hC, hsumC⟩
  -- Every element of `C` is `A i` with `i < m`, `A i ≠ A m₁` and `A i ≠ A m₂`.
  set S := (Finset.range m).filter (fun i => A i ≠ A m₁ ∧ A i ≠ A m₂) with hS
  have hCsub : C ⊆ S.image A := by
    intro c hc
    obtain ⟨⟨i, rfl⟩, hcB⟩ := hC hc
    have hle : A i ≤ ∑ j ∈ C, j :=
      Finset.single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hc
    have hi : i < m := by
      by_contra hcon
      rcases Nat.lt_or_ge i (m + 1) with h | h
      · obtain rfl : i = m := by omega
        exact hcB hmB
      · have : A (m + 1) ≤ A i :=
          not_lt.1 fun h' => by have := (hlt i (m + 1) (by omega) (by omega)).1 h'; omega
        omega
    refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_, ?_⟩, rfl⟩
    · rintro h; exact hcB (h ▸ hm₁B)
    · rintro h; exact hcB (h ▸ hm₂B)
  have h1 : ∑ j ∈ C, j ≤ ∑ i ∈ S, A i :=
    (Finset.sum_le_sum_of_subset hCsub).trans
      (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)
  -- `S` avoids `m₁` and `m₂`, whose terms are at least `1` each.
  have h2 : ∑ i ∈ S, A i + A m₁ + A m₂ ≤ ∑ i ∈ Finset.range m, A i := by
    have hsub : S ⊆ ((Finset.range m).erase m₁).erase m₂ := by
      intro i hi
      obtain ⟨hi, h₁, h₂⟩ := Finset.mem_filter.1 hi
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hi⟩⟩
      · rintro rfl; exact h₂ rfl
      · rintro rfl; exact h₁ rfl
    have e1 := Finset.add_sum_erase (Finset.range m) A (Finset.mem_range.2 (by omega : m₁ < m))
    have e2 := Finset.add_sum_erase ((Finset.range m).erase m₁) A
      (Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega : m₂ < m)⟩)
    have := Finset.sum_le_sum_of_subset (f := A) hsub
    omega
  have := hsum m (by omega)
  omega

/-! ### Sequences with `A (m + 2) = A (m + 1) + A m - (-1) ^ m`

If `A : ℕ → ℕ` is strictly increasing from index `n₀` on and satisfies
`A (m + 2) = A (m + 1) + A m - (-1) ^ m` for `m ≥ n₀`, then `A` is strongly complete. This is the
argument of Graham [Gr64d] for the sequence `n ↦ fib n - (-1) ^ n`: the subset sums have bounded
gaps [Gr64d, Lemma 1], and the identity `A r + A (r + 1) = A (r + 2) + (-1) ^ r` together with the
symmetry of the subset sums lowers the bound on the gaps by one [Gr64d, Lemma 2]. -/

namespace IsAddStronglyCompleteNatSeq

section AddTwo


variable {A : ℕ → ℕ} {n₀ k r : ℕ}

/-- The sums of `A i` over the sets of indices contained in `[k, r)`. -/
def icoSums (A : ℕ → ℕ) (k r : ℕ) : Set ℕ :=
  {s | ∃ E : Finset ℕ, E ⊆ Finset.Ico k r ∧ s = ∑ i ∈ E, A i}

/-- A sum over indices in `[k, r)` plus a sum over indices in `[r, r')` is a sum over indices in
`[k, r')`. -/
theorem add_mem_icoSums {r' s t : ℕ} (hs : s ∈ icoSums A k r) (ht : t ∈ icoSums A r r')
    (hkr : k ≤ r) (hrr : r ≤ r') : s + t ∈ icoSums A k r' := by
  obtain ⟨E, hE, rfl⟩ := hs
  obtain ⟨E', hE', rfl⟩ := ht
  have hd : Disjoint E E' := Finset.disjoint_left.2 fun i hi hi' => by
    have h1 := Finset.mem_Ico.1 (hE hi)
    have h2 := Finset.mem_Ico.1 (hE' hi')
    omega
  refine ⟨E ∪ E', fun i hi => ?_, (Finset.sum_union hd).symm⟩
  rcases Finset.mem_union.1 hi with h | h
  · have h1 := Finset.mem_Ico.1 (hE h)
    exact Finset.mem_Ico.2 ⟨h1.1, by omega⟩
  · have h1 := Finset.mem_Ico.1 (hE' h)
    exact Finset.mem_Ico.2 ⟨by omega, h1.2⟩

/-- `icoSums A k r` grows with the interval `[k, r)`. -/
theorem icoSums_mono {k' r' s : ℕ} (hk : k ≤ k') (hr : r' ≤ r) (hs : s ∈ icoSums A k' r') :
    s ∈ icoSums A k r := by
  obtain ⟨E, hE, rfl⟩ := hs
  exact ⟨E, hE.trans (Finset.Ico_subset_Ico hk hr), rfl⟩

/-- A single term `A i` with `k ≤ i < r` belongs to `icoSums A k r`. -/
theorem self_mem_icoSums {i : ℕ} (hi : k ≤ i) (hi' : i < r) : A i ∈ icoSums A k r :=
  ⟨{i}, Finset.singleton_subset_iff.2 (Finset.mem_Ico.2 ⟨hi, hi'⟩), by simp⟩

/-- `icoSums A k r` is symmetric about half of the sum of all terms `A i` with `k ≤ i < r`. -/
theorem exists_add_eq_sum_of_mem_icoSums {s : ℕ} (hs : s ∈ icoSums A k r) :
    ∃ s' ∈ icoSums A k r, s + s' = ∑ i ∈ Finset.Ico k r, A i := by
  obtain ⟨E, hE, rfl⟩ := hs
  exact ⟨_, ⟨Finset.Ico k r \ E, Finset.sdiff_subset, rfl⟩, by
    rw [add_comm]; exact Finset.sum_sdiff hE⟩

/-- Parity bookkeeping for the indicator of the even numbers. -/
theorem ite_even_add (r : ℕ) :
    ((if Even (r + 1) then 1 else 0 : ℕ) + (if Even r then 1 else 0) = 1) ∧
      ((if Even r then 1 else 0 : ℕ) + (if Even r then 0 else 1) = 1) := by
  by_cases he : Even r <;> simp [Nat.even_add_one, he]

/-- A sequence that is strictly increasing from index `n₀` on grows at least linearly. -/
theorem sub_le_of_strictMono (hA : StrictMono fun i => A (n₀ + i)) (hr : n₀ ≤ r) :
    r - n₀ ≤ A r := by
  have h := hA.id_le (r - n₀)
  rwa [show n₀ + (r - n₀) = r by omega] at h

/-- The analogue of [Gr64d, Eq. (1)] for the terms with index in `[k, r)`. -/
theorem sum_Ico_add (hrec : ∀ m, n₀ ≤ m → A (m + 2) + (if Even m then 1 else 0) =
    A (m + 1) + A m + (if Even m then 0 else 1)) (hk : n₀ ≤ k) (hkr : k ≤ r) :
    ∑ i ∈ Finset.Ico k r, A i + A (k + 1) + (if Even r then 1 else 0) =
      A (r + 1) + (if Even k then 1 else 0) := by
  induction r, hkr using Nat.le_induction with
  | base => simp
  | succ r hkr ih =>
    have h := hrec r (hk.trans hkr)
    have hpar := ite_even_add r
    have hn : A (r + 1 + 1) = A (r + 2) := rfl
    rw [Finset.sum_Ico_succ_top hkr]
    omega

/-- For even `y` the numbers `A y + m`, and for odd `y` the numbers `A y - m`, are sums of terms
with index in `[y - 2 * m, y]`. This is the identity
`A (y - 1) + A (y - 3) + ⋯ + A (y - 2 * m + 1) + A (y - 2 * m) = A y + (-1) ^ y * m`. -/
theorem exists_mem_icoSums_add (hrec : ∀ m, n₀ ≤ m → A (m + 2) + (if Even m then 1 else 0) =
    A (m + 1) + A m + (if Even m then 0 else 1)) {j : ℕ} (hj : n₀ ≤ j) (m y : ℕ)
    (hy : j + 2 * m ≤ y) :
    ∃ s ∈ icoSums A j (y + 1), s + (if Even y then 0 else m) = A y + (if Even y then m else 0) := by
  induction m generalizing y with
  | zero => exact ⟨A y, self_mem_icoSums (by omega) (Nat.lt_succ_self y), by simp⟩
  | succ m ih =>
    obtain ⟨y, rfl⟩ : ∃ y', y = y' + 2 := ⟨y - 2, by omega⟩
    obtain ⟨s, hs, hsum⟩ := ih y (by omega)
    have h := hrec y (by omega)
    have hmem : s + A (y + 1) ∈ icoSums A j (y + 2 + 1) :=
      add_mem_icoSums hs (self_mem_icoSums le_rfl (by omega)) (by omega) (by omega)
    refine ⟨s + A (y + 1), hmem, ?_⟩
    by_cases he : Even y
    · have he2 : Even (y + 2) := he.add (by decide)
      simp only [ite_eq_left he, ite_eq_left he2] at h hsum ⊢
      omega
    · have he2 : ¬ Even (y + 2) := fun h2 => he ((Nat.even_add.1 h2).2 (by decide))
      simp only [ite_eq_right he, ite_eq_right he2] at h hsum ⊢
      omega

/-- All integers within a fixed distance `R` of `A y` are sums of terms with index in `[k, y]`,
for all sufficiently large even `y`. This is result (a) in the proof of [Gr64d, Lemma 2]. -/
theorem exists_forall_even_mem_icoSums (hrec : ∀ m, n₀ ≤ m → A (m + 2) + (if Even m then 1 else 0) =
    A (m + 1) + A m + (if Even m then 0 else 1)) (hA : StrictMono fun i => A (n₀ + i))
    (hk : n₀ ≤ k) (R : ℕ) :
    ∃ t, ∀ y, t ≤ y → Even y → ∀ x, A y ≤ x + R → x ≤ A y + R → x ∈ icoSums A k (y + 1) := by
  refine ⟨k + 2 * R + 1 + 2 * A (k + R + 1 + 1) + 2, fun y hy hye x hx1 hx2 => ?_⟩
  rcases Nat.le_total (A y) x with hx | hx
  · -- Above `A y`: use the identity directly.
    obtain ⟨s, hs, hsum⟩ := exists_mem_icoSums_add hrec hk (x - A y) y (by omega)
    simp only [ite_eq_left hye] at hsum
    rwa [show x = s by omega]
  · -- Below `A y`: reflect the sums just below `A (y - 1)` with index in `[k + R + 1, y)`.
    set k' := k + R + 1 with hk'
    have hc := sub_le_of_strictMono hA (show n₀ ≤ k' + 1 by omega)
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    have hzo : ¬ Even z := by
      intro hz
      exact (Nat.even_add_one.1 hye) hz
    have hS := sum_Ico_add hrec (show n₀ ≤ k' by omega) (show k' ≤ z + 1 by omega)
    have hz := hrec z (by omega)
    have hn : A (z + 1 + 1) = A (z + 2) := rfl
    have he1 : (if Even k' then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
    simp only [ite_eq_left hye] at hS
    simp only [ite_eq_right hzo] at hz
    obtain ⟨s, hs, hsum⟩ := exists_mem_icoSums_add hrec (show n₀ ≤ k' by omega)
      (x + A (k' + 1) - (if Even k' then 1 else 0) - A (z + 1)) z (by omega)
    simp only [ite_eq_right hzo] at hsum
    obtain ⟨s', hs', hss⟩ := exists_add_eq_sum_of_mem_icoSums hs
    rw [show x = s' by omega]
    exact icoSums_mono (by omega) (by omega) hs'

/-- All integers within a fixed distance `R` of `A z` are sums of terms with index in `[k, z]`,
for all sufficiently large `z`. This is result (a) in the proof of [Gr64d, Lemma 2]. -/
theorem exists_forall_mem_icoSums (hrec : ∀ m, n₀ ≤ m → A (m + 2) + (if Even m then 1 else 0) =
    A (m + 1) + A m + (if Even m then 0 else 1)) (hA : StrictMono fun i => A (n₀ + i))
    (hk : n₀ ≤ k) (R : ℕ) :
    ∃ t, ∀ z, t ≤ z → ∀ x, A z ≤ x + R → x ≤ A z + R → x ∈ icoSums A k (z + 1) := by
  obtain ⟨t, ht⟩ := exists_forall_even_mem_icoSums hrec hA hk (R + A (k + 1) + 2)
  refine ⟨t + k + 2 * R + A (k + 1) + 3, fun z hz x hx1 hx2 => ?_⟩
  by_cases hze : Even z
  · exact ht z (by omega) hze x (by omega) (by omega)
  rcases Nat.le_total x (A z) with hx | hx
  · -- Below `A z`: use the identity directly.
    obtain ⟨s, hs, hsum⟩ := exists_mem_icoSums_add hrec hk (A z - x) z (by omega)
    simp only [ite_eq_right hze] at hsum
    rwa [show x = s by omega]
  · -- Above `A z`: reflect the sums near `A (z - 1)`.
    obtain ⟨y, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
    have hye : Even y := by
      by_contra hy
      exact hze (Nat.even_add_one.2 hy)
    have hS := sum_Ico_add hrec hk (show k ≤ y + 1 by omega)
    have hy := hrec y (by omega)
    have hn : A (y + 1 + 1) = A (y + 2) := rfl
    have hlin := sub_le_of_strictMono hA (show n₀ ≤ y by omega)
    have he1 : (if Even k then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
    simp only [ite_eq_right hze] at hS
    simp only [ite_eq_left hye] at hy
    have hs := ht y (by omega) hye
      (A y + (if Even k then 1 else 0) - (A (k + 1) + 1 + (x - A (y + 1)))) (by omega) (by omega)
    obtain ⟨s', hs', hss⟩ := exists_add_eq_sum_of_mem_icoSums hs
    rw [show x = s' by omega]
    exact icoSums_mono le_rfl (Nat.le_succ _) hs'

/-- The sums of terms with index in `[k, r)` have gaps of length at most `A (k + 1)` up to the sum
of all these terms. This is [Gr64d, Lemma 1]. -/
theorem exists_mem_icoSums_le_add (hrec : ∀ m, n₀ ≤ m → A (m + 2) + (if Even m then 1 else 0) =
    A (m + 1) + A m + (if Even m then 0 else 1)) (hA : StrictMono fun i => A (n₀ + i))
    (hk : n₀ ≤ k) (hkr : k ≤ r) {x : ℕ} (hx : x ≤ ∑ i ∈ Finset.Ico k r, A i) :
    ∃ p ∈ icoSums A k r, x ≤ p ∧ p ≤ x + A (k + 1) := by
  induction r, hkr using Nat.le_induction generalizing x with
  | base =>
    have hx0 : x = 0 := by simpa using hx
    exact ⟨0, ⟨∅, by simp, by simp⟩, by omega, by omega⟩
  | succ r hkr ih =>
    rw [Finset.sum_Ico_succ_top hkr] at hx
    by_cases h1 : x ≤ ∑ i ∈ Finset.Ico k r, A i
    · obtain ⟨p, hp, hp1, hp2⟩ := ih h1
      exact ⟨p, icoSums_mono le_rfl (Nat.le_succ r) hp, hp1, hp2⟩
    by_cases h2 : A r ≤ x
    · obtain ⟨p, hp, hp1, hp2⟩ := ih (x := x - A r) (by omega)
      exact ⟨p + A r, add_mem_icoSums hp (self_mem_icoSums le_rfl (Nat.lt_succ_self r)) hkr
        (Nat.le_succ r), by omega, by omega⟩
    · have hS := sum_Ico_add hrec hk hkr
      have hlt : A r < A (r + 1) := by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (hk.trans hkr)
        exact hA (Nat.lt_succ_self i)
      have he1 : (if Even r then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
      exact ⟨A r, self_mem_icoSums hkr (Nat.lt_succ_self r), by omega, by omega⟩

/-- If the sums of terms with index in `[k, r)` have gaps of length at most `w + 1` away from the
two ends, for all large `r`, then they have gaps of length at most `w` away from the two ends, for
all large `r`. This is [Gr64d, Lemma 2]. -/
theorem exists_forall_mem_icoSums_le_add (hrec : ∀ m, n₀ ≤ m →
    A (m + 2) + (if Even m then 1 else 0) = A (m + 1) + A m + (if Even m then 0 else 1))
    (hA : StrictMono fun i => A (n₀ + i)) (hk : n₀ ≤ k) (w : ℕ)
    (h : ∃ A₀ r₀, ∀ r, r₀ ≤ r → ∀ x, A₀ ≤ x → x + A₀ ≤ ∑ i ∈ Finset.Ico k r, A i →
      ∃ p ∈ icoSums A k r, x ≤ p ∧ p ≤ x + (w + 1)) :
    ∃ A₀ r₀, ∀ r, r₀ ≤ r → ∀ x, A₀ ≤ x → x + A₀ ≤ ∑ i ∈ Finset.Ico k r, A i →
      ∃ p ∈ icoSums A k r, x ≤ p ∧ p ≤ x + w := by
  obtain ⟨A₀, r₀, h⟩ := h
  set R := A₀ + A (k + 1) + 2 with hR
  obtain ⟨t, ht⟩ := exists_forall_mem_icoSums hrec hA hk R
  set z₀ := t + r₀ + k + 2 with hz₀
  -- Step 1: gaps of length at most `w` in `[A z - R, A (z + 1) - R]`.
  have hB : ∀ z, z₀ ≤ z → ∀ x, A z ≤ x + R → x + R ≤ A (z + 1) →
      ∃ p ∈ icoSums A k (z + 1), x ≤ p ∧ p ≤ x + w := by
    intro z hz x hx1 hx2
    by_cases hx : x ≤ A z + R
    · exact ⟨x, ht z (by omega) x hx1 hx, le_rfl, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, z = r + 2 := ⟨z - 2, by omega⟩
    have hr := hrec r (by omega)
    have hr1 := hrec (r + 1) (by omega)
    have hn : A (r + 1 + 1) = A (r + 2) := rfl
    have hn' : A (r + 1 + 2) = A (r + 2 + 1) := rfl
    have hS := sum_Ico_add hrec hk (show k ≤ r by omega)
    have hp0 := ite_even_add r
    have hp1 := ite_even_add (r + 1)
    have he1 : (if Even k then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
    have hu1 : A (r + 2) ∈ icoSums A r (r + 2 + 1) := self_mem_icoSums (by omega) (by omega)
    have hu2 : A r + A (r + 1) ∈ icoSums A r (r + 2 + 1) :=
      add_mem_icoSums (self_mem_icoSums le_rfl (Nat.lt_succ_self r))
        (self_mem_icoSums le_rfl (by omega)) (Nat.le_succ r) (by omega)
    by_cases he : Even r
    · have he' : (if Even r then 1 else 0 : ℕ) = 1 := ite_eq_left he
      obtain ⟨p, hp, hp1, hp2⟩ := h r (by omega) (x - A (r + 2) - 1) (by omega) (by omega)
      by_cases hpx : p = x - A (r + 2) - 1
      · exact ⟨p + (A r + A (r + 1)), add_mem_icoSums hp hu2 (by omega) (by omega),
          by omega, by omega⟩
      · exact ⟨p + A (r + 2), add_mem_icoSums hp hu1 (by omega) (by omega), by omega, by omega⟩
    · have he' : (if Even r then 1 else 0 : ℕ) = 0 := ite_eq_right he
      obtain ⟨p, hp, hp1, hp2⟩ := h r (by omega) (x - A (r + 2)) (by omega) (by omega)
      by_cases hpx : p ≤ x - A (r + 2) + w
      · exact ⟨p + A (r + 2), add_mem_icoSums hp hu1 (by omega) (by omega), by omega, by omega⟩
      · exact ⟨p + (A r + A (r + 1)), add_mem_icoSums hp hu2 (by omega) (by omega),
          by omega, by omega⟩
  -- Step 2: gaps of length at most `w` in `[A z₀, A r - R]`.
  have hC : ∀ r, z₀ + 1 ≤ r → ∀ x, A z₀ ≤ x + R → x + R ≤ A r →
      ∃ p ∈ icoSums A k r, x ≤ p ∧ p ≤ x + w := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact hB z₀ le_rfl
    | succ r hr ih =>
      intro x hx1 hx2
      by_cases hx : x + R ≤ A r
      · obtain ⟨p, hp, hp1, hp2⟩ := ih x hx1 hx
        exact ⟨p, icoSums_mono le_rfl (Nat.le_succ r) hp, hp1, hp2⟩
      · exact hB r (by omega) x (by omega) hx2
  -- Step 3: the other half follows by symmetry.
  refine ⟨A z₀ + w, z₀ + n₀ + 2 * R + 8, fun r hr x hx1 hx2 => ?_⟩
  by_cases hc : x + R ≤ A r
  · exact hC r (by omega) x (by omega) hc
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have hS := sum_Ico_add hrec hk (show k ≤ r' + 2 by omega)
  have hr := hrec r' (by omega)
  have hr1 := hrec (r' + 1) (by omega)
  have hn : A (r' + 1 + 1) = A (r' + 2) := rfl
  have hn' : A (r' + 1 + 2) = A (r' + 2 + 1) := rfl
  have hlin := sub_le_of_strictMono hA (show n₀ ≤ r' by omega)
  have hp0 := ite_even_add r'
  have hp1 := ite_even_add (r' + 1)
  have hp2 := ite_even_add (r' + 2)
  have he1 : (if Even k then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
  obtain ⟨p, hp, hp1', hp2'⟩ := hC (r' + 2) (by omega)
    (∑ i ∈ Finset.Ico k (r' + 2), A i - (x + w)) (by omega) (by omega)
  obtain ⟨p', hp', hpp⟩ := exists_add_eq_sum_of_mem_icoSums hp
  exact ⟨p', hp', by omega, by omega⟩

/-- For `A` as in `of_add_two` and `k ≥ n₀`, there is `A₀` such that, for all large `r`, every
integer in `[A₀, T - A₀]` is a sum of terms with index in `[k, r)`, where `T` is the sum of all
these terms. This is [Gr64d, Lemma 2] applied `A (k + 1)` times to [Gr64d, Lemma 1]. -/
theorem exists_forall_mem_icoSums_of_add_two (hrec : ∀ m, n₀ ≤ m →
    A (m + 2) + (if Even m then 1 else 0) = A (m + 1) + A m + (if Even m then 0 else 1))
    (hA : StrictMono fun i => A (n₀ + i)) (hk : n₀ ≤ k) :
    ∃ A₀ r₀, ∀ r, r₀ ≤ r → ∀ x, A₀ ≤ x → x + A₀ ≤ ∑ i ∈ Finset.Ico k r, A i →
      x ∈ icoSums A k r := by
  -- Remove the gaps one unit at a time, starting from the bound `A (k + 1)`.
  have hgap : ∀ w, (∃ A₀ r₀, ∀ r, r₀ ≤ r → ∀ x, A₀ ≤ x → x + A₀ ≤ ∑ i ∈ Finset.Ico k r, A i →
      ∃ p ∈ icoSums A k r, x ≤ p ∧ p ≤ x + w) →
      ∃ A₀ r₀, ∀ r, r₀ ≤ r → ∀ x, A₀ ≤ x → x + A₀ ≤ ∑ i ∈ Finset.Ico k r, A i →
        ∃ p ∈ icoSums A k r, x ≤ p ∧ p ≤ x + 0 := by
    intro w
    induction w with
    | zero => exact id
    | succ w ih => exact fun h => ih (exists_forall_mem_icoSums_le_add hrec hA hk w h)
  obtain ⟨A₀, r₀, h⟩ := hgap (A (k + 1)) ⟨0, k, fun r hr x _ hx =>
    exists_mem_icoSums_le_add hrec hA hk hr (by omega)⟩
  refine ⟨A₀, r₀, fun r hr x hx1 hx2 => ?_⟩
  obtain ⟨p, hp, hp1, hp2⟩ := h r hr x hx1 hx2
  rwa [show x = p by omega]

/-- If `A` is strictly increasing from index `n₀ ≤ k` on and every integer `x ≥ A₀` is a sum of
terms with index in some `[k, r)`, then the terms with index at least `k` form a complete set. -/
theorem isAddComplete_of_forall_mem_icoSums (hA : StrictMono fun i => A (n₀ + i))
    (hk : n₀ ≤ k) {A₀ : ℕ} (h : ∀ x, A₀ ≤ x → ∃ r, x ∈ icoSums A k r) :
    IsAddComplete (Set.range fun m => A (k + m)) := by
  rw [IsAddComplete, Filter.eventually_atTop]
  refine ⟨A₀, fun x hx => ?_⟩
  obtain ⟨r, E, hE, rfl⟩ := h x hx
  have hinj : Set.InjOn A E := by
    intro i hi j hj hij
    have hi' := (Finset.mem_Ico.1 (hE hi)).1
    have hj' := (Finset.mem_Ico.1 (hE hj)).1
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show n₀ ≤ i by omega)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show n₀ ≤ j by omega)
    rw [hA.injective hij]
  refine ⟨E.image A, fun b hb => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    have hi' := (Finset.mem_Ico.1 (hE hi)).1
    exact ⟨i - k, by simp only; congr 1; omega⟩
  · rw [Finset.sum_image hinj]

/-- If every integer in `[A₀, T - A₀]` is a sum of terms with index in `[k, r)`, where `T` is the
sum of all these terms, and every later term satisfies `A n + 2 * A₀ ≤ A k + ⋯ + A (n - 1) + 1`,
then the terms with index at least `k` form a complete set: adding the term `A n` keeps the
represented integers an interval. -/
theorem isAddComplete_of_forall_add_le (hA : StrictMono fun i => A (n₀ + i)) (hk : n₀ ≤ k)
    (hkr : k ≤ r) {A₀ : ℕ}
    (hcert : ∀ x, A₀ ≤ x → x + A₀ ≤ ∑ i ∈ Finset.Ico k r, A i → x ∈ icoSums A k r)
    (hlock : ∀ n, r ≤ n → A n + 2 * A₀ ≤ ∑ i ∈ Finset.Ico k n, A i + 1) :
    IsAddComplete (Set.range fun m => A (k + m)) := by
  have hall : ∀ n, r ≤ n → ∀ x, A₀ ≤ x → x + A₀ ≤ ∑ i ∈ Finset.Ico k n, A i →
      x ∈ icoSums A k n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hcert
    | succ n hn ih =>
      intro x hx1 hx2
      rw [Finset.sum_Ico_succ_top (hkr.trans hn)] at hx2
      have hl := hlock n hn
      by_cases hx : x + A₀ ≤ ∑ i ∈ Finset.Ico k n, A i
      · exact icoSums_mono le_rfl (Nat.le_succ n) (ih x hx1 hx)
      · rw [show x = (x - A n) + A n by omega]
        exact add_mem_icoSums (ih (x - A n) (by omega) (by omega))
          (self_mem_icoSums le_rfl (Nat.lt_succ_self n)) (hkr.trans hn) (Nat.le_succ n)
  refine isAddComplete_of_forall_mem_icoSums hA hk (A₀ := A₀) fun x hx => ?_
  set n := r + x + A₀ + n₀ + 2 with hn
  have hlin := sub_le_of_strictMono hA (show n₀ ≤ n - 1 by omega)
  have hle : A (n - 1) ≤ ∑ i ∈ Finset.Ico k n, A i :=
    Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  exact ⟨n, hall n (by omega) x hx (by omega)⟩

/-- A sequence `A : ℕ → ℕ` that is strictly increasing from index `n₀` on and satisfies
`A (m + 2) = A (m + 1) + A m - (-1) ^ m` for `m ≥ n₀` is strongly complete. This is the theorem
of Graham [Gr64d] for the sequence `n ↦ fib n - (-1) ^ n`. -/
theorem of_add_two (hrec : ∀ m, n₀ ≤ m →
    A (m + 2) + (if Even m then 1 else 0) = A (m + 1) + A m + (if Even m then 0 else 1))
    (hA : StrictMono fun i => A (n₀ + i)) : IsAddStronglyCompleteNatSeq A := by
  intro n
  set k := n + n₀ with hk
  refine IsAddComplete.mono (A := Set.range fun m => A (k + m)) ?_ ?_
  · rintro _ ⟨m, rfl⟩
    exact ⟨n₀ + m, by simp only [hk]; congr 1; omega⟩
  obtain ⟨A₀, r₀, h⟩ := exists_forall_mem_icoSums_of_add_two hrec hA (show n₀ ≤ k by omega)
  refine isAddComplete_of_forall_mem_icoSums hA (show n₀ ≤ k by omega) (A₀ := A₀) fun x hx => ?_
  -- The sum of all terms with index in `[k, r)` is large for large `r`.
  set r := r₀ + k + x + A₀ + 1 with hr
  have hlin := sub_le_of_strictMono hA (show n₀ ≤ r - 1 by omega)
  have hle : A (r - 1) ≤ ∑ i ∈ Finset.Ico k r, A i :=
    Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  exact ⟨r, h r (by omega) x hx (by omega)⟩

end AddTwo

/-! ### A strongly complete sequence whose successive ratios do not tend to the golden ratio

This answers the question of Erdős and Graham [ErGr80] recorded as Erdős Problem 346. The
construction is a variant of the counterexample written by GPT Pro (prompted by Price) and recorded
at erdosproblems.com/346.

For a set `P` of indices let `a = pertSeq P` be given by `a 0 = 2` and
`a (m + 1) = a 0 + ⋯ + a (m - 1) + b m`, where `b m = a m / 2` if `m ∈ P` and `b m = [m even]`
otherwise. Away from `P` this is the recurrence of `of_add_two`. Since
`a (m + 1) ≥ a 0 + ⋯ + a (m - 1)`, removing infinitely many terms destroys completeness
(`not_isAddComplete_range_diff_of_sum_range_le`), and `a (m + 1) / a m ≥ 6 / 5` for `m ≥ 3`.

At a perturbation `m ∈ P` with `m - 1 ∉ P` the ratio `a (m + 1) / a m` is close to `2`. The
perturbations are placed one at a time (`pertStage`): after the perturbations `F`, all below `k`,
the sequence `pertSeq F` satisfies the recurrence of `of_add_two` from `k` on, so for large `r`
every integer in `[A₀, T - A₀]` is a sum of its terms with index in `[k, r)`
(`exists_forall_mem_icoSums_of_add_two`). The next perturbation is placed at such an `r` with
`a (r - 1)` large (`PertGood`). Every later step only adds terms with
`a n + 2 * A₀ ≤ a k + ⋯ + a (n - 1) + 1`, so the represented interval persists
(`isAddComplete_of_forall_add_le`) and the tail from `k` stays complete.
-/

section Perturbed

open Classical in
/-- The pair `(pertSeq P m, pertSeq P 0 + ⋯ + pertSeq P (m - 1))`. -/
noncomputable def pertPair (P : Set ℕ) : ℕ → ℕ × ℕ
  | 0 => (2, 0)
  | m + 1 => ((pertPair P m).2 +
      (if m ∈ P then (pertPair P m).1 / 2 else if Even m then 1 else 0),
      (pertPair P m).2 + (pertPair P m).1)

/-- The sequence `a 0 = 2`, `a (m + 1) = a 0 + ⋯ + a (m - 1) + pertTerm P m`. -/
noncomputable def pertSeq (P : Set ℕ) (m : ℕ) : ℕ := (pertPair P m).1

open Classical in
/-- The excess `a (m + 1) - (a 0 + ⋯ + a (m - 1))`: `a m / 2` on `P`, `[m even]` elsewhere. -/
noncomputable def pertTerm (P : Set ℕ) (m : ℕ) : ℕ :=
  if m ∈ P then pertSeq P m / 2 else if Even m then 1 else 0

variable {P Q : Set ℕ} {m : ℕ}

/-- The second component of `pertPair` is the partial sum. -/
theorem pertPair_snd (P : Set ℕ) (m : ℕ) :
    (pertPair P m).2 = ∑ i ∈ Finset.range m, pertSeq P i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- The first term. -/
theorem pertSeq_zero (P : Set ℕ) : pertSeq P 0 = 2 := rfl

/-- The defining recursion of `pertSeq`. -/
theorem pertSeq_succ (P : Set ℕ) (m : ℕ) :
    pertSeq P (m + 1) = ∑ i ∈ Finset.range m, pertSeq P i + pertTerm P m := by
  rw [← pertPair_snd]; rfl

/-- `pertPair P m` only depends on `P ∩ [0, m)`. -/
theorem pertPair_congr (h : ∀ i < m, (i ∈ P ↔ i ∈ Q)) : pertPair P m = pertPair Q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih fun i hi => h i (by omega)
    have hm := h m (by omega)
    simp only [pertPair, ih']
    by_cases hP : m ∈ P
    · simp [hP, hm.1 hP]
    · simp [hP, mt hm.2 hP]

/-- `pertSeq P m` only depends on `P ∩ [0, m)`. -/
theorem pertSeq_congr (h : ∀ i < m, (i ∈ P ↔ i ∈ Q)) : pertSeq P m = pertSeq Q m := by
  rw [pertSeq, pertSeq, pertPair_congr h]

/-- `a 0 + ⋯ + a (m - 1) ≤ a (m + 1)`. -/
theorem sum_range_le_pertSeq (P : Set ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range m, pertSeq P i ≤ pertSeq P (m + 1) := by
  rw [pertSeq_succ]; omega

/-- All terms except `a 1 = 1` are at least `2`. -/
theorem two_le_pertSeq (P : Set ℕ) {m : ℕ} (hm : m ≠ 1) : 2 ≤ pertSeq P m := by
  obtain _ | m := m
  · rfl
  · have h := sum_range_le_pertSeq P m
    have h0 : pertSeq P 0 ≤ ∑ i ∈ Finset.range m, pertSeq P i :=
      Finset.single_le_sum (f := pertSeq P) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    rw [pertSeq_zero] at h0
    omega

/-- The excess is at most half of the term. -/
theorem two_mul_pertTerm_le (P : Set ℕ) (m : ℕ) : 2 * pertTerm P m ≤ pertSeq P m := by
  unfold pertTerm
  split_ifs with h1 h2
  · omega
  · have : m ≠ 1 := by rintro rfl; exact absurd h2 (by decide)
    have := two_le_pertSeq P this
    omega
  · omega

/-- The second order recurrence `a (m + 2) = a (m + 1) + a m + b (m + 1) - b m`. -/
theorem pertSeq_add_two (P : Set ℕ) (m : ℕ) :
    pertSeq P (m + 2) + pertTerm P m = pertSeq P (m + 1) + pertSeq P m + pertTerm P (m + 1) := by
  rw [pertSeq_succ P (m + 1), pertSeq_succ P m, Finset.sum_range_succ]
  omega

/-- All terms are positive. -/
theorem one_le_pertSeq (P : Set ℕ) (m : ℕ) : 1 ≤ pertSeq P m := by
  rcases eq_or_ne m 1 with rfl | hm
  · rw [pertSeq_succ]; simp [pertTerm]; split_ifs <;> simp_all [pertSeq_zero]
  · have := two_le_pertSeq P hm; omega

/-- The sequence is strictly increasing from index `1` on. -/
theorem pertSeq_lt_succ (P : Set ℕ) {m : ℕ} (hm : 1 ≤ m) : pertSeq P m < pertSeq P (m + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h := pertSeq_add_two P m
  have h1 := two_mul_pertTerm_le P m
  have h2 := one_le_pertSeq P m
  have hn : pertSeq P (m + 1 + 1) = pertSeq P (m + 2) := rfl
  omega

/-- The sequence is strictly increasing from index `1` on. -/
theorem pertSeq_strictMono (P : Set ℕ) : StrictMono fun i => pertSeq P (1 + i) :=
  strictMono_nat_of_lt_succ fun i => by
    have := pertSeq_lt_succ P (show 1 ≤ 1 + i by omega)
    rwa [show 1 + (i + 1) = 1 + i + 1 by omega]

/-- The sequence is monotone from index `1` on. -/
theorem pertSeq_mono (P : Set ℕ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    pertSeq P m ≤ pertSeq P n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h := (pertSeq_strictMono P).monotone (show a ≤ a + b by omega)
  simpa only [add_assoc] using h

/-- `a 0 + ⋯ + a (m - 1) ≤ 2 a m` for `m ≥ 2`. -/
theorem sum_range_le_two_mul (P : Set ℕ) {m : ℕ} (hm : 2 ≤ m) :
    ∑ i ∈ Finset.range m, pertSeq P i ≤ 2 * pertSeq P m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ]
  have h1 := sum_range_le_pertSeq P m
  have h2 := pertSeq_mono P (show 1 ≤ m by omega) (show m ≤ m + 1 by omega)
  omega

/-- `a (m + 1) / a m ≥ 6 / 5` for `m ≥ 3`. -/
theorem six_mul_le (P : Set ℕ) {m : ℕ} (hm : 3 ≤ m) :
    6 * pertSeq P m ≤ 5 * pertSeq P (m + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h := pertSeq_add_two P m
  have h1 := two_mul_pertTerm_le P m
  have h2 := two_mul_pertTerm_le P (m + 1)
  have h3 := sum_range_le_two_mul P (show 2 ≤ m by omega)
  have h4 := pertSeq_succ P m
  have hn : pertSeq P (m + 1 + 1) = pertSeq P (m + 2) := rfl
  omega

/-- At a perturbation `m ∈ P` with `m - 1 ∉ P`, `a (m + 1) ≥ 2 a m - 2`. -/
theorem two_mul_sub_le (P : Set ℕ) {m : ℕ} (hm : 3 ≤ m) (hP : m ∈ P) (hP' : m - 1 ∉ P) :
    2 * pertSeq P m ≤ pertSeq P (m + 1) + 2 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hP'
  have h4 := pertSeq_succ P m
  have h5 := pertSeq_succ P (m + 1)
  have ht : pertTerm P (m + 1) = pertSeq P (m + 1) / 2 := ite_eq_left hP
  have ht' : pertTerm P m ≤ 1 := by
    simp only [pertTerm, ite_eq_right hP']; split_ifs <;> omega
  have h3 := sum_range_le_two_mul P (show 2 ≤ m by omega)
  rw [Finset.sum_range_succ] at h5
  omega

/-- Away from `P` the sequence satisfies the recurrence of `of_add_two`. -/
theorem pertSeq_add_two_of_notMem (hm : m ∉ P) (hm' : m + 1 ∉ P) :
    pertSeq P (m + 2) + (if Even m then 1 else 0) =
      pertSeq P (m + 1) + pertSeq P m + (if Even m then 0 else 1) := by
  have h := pertSeq_add_two P m
  have e1 : pertTerm P m = if Even m then 1 else 0 := ite_eq_right hm
  have e2 : pertTerm P (m + 1) = if Even m then 0 else 1 := by
    simp only [pertTerm, ite_eq_right hm', Nat.even_add_one]
    by_cases he : Even m <;> simp [he]
  omega


/-- `icoSums A k r` only depends on the terms with index in `[k, r)`. -/
theorem icoSums_congr {A B : ℕ → ℕ} {k r : ℕ} (h : ∀ i, k ≤ i → i < r → A i = B i) :
    icoSums A k r = icoSums B k r := by
  ext s
  constructor
  · rintro ⟨E, hE, rfl⟩
    refine ⟨E, hE, Finset.sum_congr rfl fun i hi => ?_⟩
    have := Finset.mem_Ico.1 (hE hi)
    exact h i this.1 this.2
  · rintro ⟨E, hE, rfl⟩
    refine ⟨E, hE, Finset.sum_congr rfl fun i hi => ?_⟩
    have := Finset.mem_Ico.1 (hE hi)
    exact (h i this.1 this.2).symm

/-- `r` is a good place for the next perturbation after the perturbations `F`, all below `k`:
the terms of `pertSeq F` with index in `[k, r)` represent an interval `[A₀, T - A₀]` and
`a (r - 1)` is large compared with `A₀` and `a 0 + ⋯ + a (k - 1)`. -/
def PertGood (F : Finset ℕ) (k r : ℕ) : Prop :=
  k + 1 ≤ r ∧ 100 ≤ pertSeq F (r - 1) ∧ ∃ A₀,
    2 * (2 * A₀ + ∑ i ∈ Finset.range k, pertSeq F i) ≤ pertSeq F (r - 1) ∧
    ∀ x, A₀ ≤ x → x + A₀ ≤ ∑ i ∈ Finset.Ico k r, pertSeq F i → x ∈ icoSums (pertSeq F) k r

/-- Good places exist, by Graham's theorem for the unperturbed continuation. -/
theorem exists_pertGood {F : Finset ℕ} {k : ℕ} (hF : ∀ i ∈ F, i < k) (hk : 1 ≤ k) :
    ∃ r, PertGood F k r := by
  have hrec : ∀ m, k ≤ m → pertSeq F (m + 2) + (if Even m then 1 else 0) =
      pertSeq F (m + 1) + pertSeq F m + (if Even m then 0 else 1) := fun m hm =>
    pertSeq_add_two_of_notMem (fun h => by have := hF m h; omega)
      (fun h => by have := hF _ h; omega)
  have hmono : StrictMono fun i => pertSeq F (k + i) :=
    strictMono_nat_of_lt_succ fun i => pertSeq_lt_succ (F : Set ℕ) (show 1 ≤ k + i by omega)
  obtain ⟨A₀, r₀, hc⟩ := exists_forall_mem_icoSums_of_add_two hrec hmono le_rfl
  set B := 2 * (2 * A₀ + ∑ i ∈ Finset.range k, pertSeq F i) + 100 with hB
  have hlin : r₀ + k + B ≤ pertSeq F (r₀ + k + B + 2 - 1) := by
    have h := (pertSeq_strictMono (F : Set ℕ)).id_le (r₀ + k + B)
    rwa [show 1 + (r₀ + k + B) = r₀ + k + B + 2 - 1 by omega] at h
  exact ⟨r₀ + k + B + 2, by omega, by omega, A₀, by omega, hc _ (by omega)⟩

/-- The next perturbation index: the least good place. -/
noncomputable def pertNext (F : Finset ℕ) (k : ℕ) : ℕ := sInf {r | PertGood F k r}

/-- The perturbations chosen in the first `j` stages, and a strict upper bound for them. -/
noncomputable def pertStage : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 3)
  | j + 1 => (insert (pertNext (pertStage j).1 (pertStage j).2) (pertStage j).1,
      pertNext (pertStage j).1 (pertStage j).2 + 3)

/-- All perturbation indices. -/
def pertSet : Set ℕ := {i | ∃ j, i ∈ (pertStage j).1}

/-- The invariants of the stages; in particular each `pertNext` is a good place. -/
theorem pertStage_spec (j : ℕ) : (∀ i ∈ (pertStage j).1, i < (pertStage j).2) ∧
    3 + j ≤ (pertStage j).2 ∧
    PertGood (pertStage j).1 (pertStage j).2 (pertNext (pertStage j).1 (pertStage j).2) := by
  have key : ∀ j, (∀ i ∈ (pertStage j).1, i < (pertStage j).2) ∧ 3 + j ≤ (pertStage j).2 →
      PertGood (pertStage j).1 (pertStage j).2 (pertNext (pertStage j).1 (pertStage j).2) :=
    fun j h => Nat.sInf_mem (s := {r | PertGood (pertStage j).1 (pertStage j).2 r})
      (exists_pertGood h.1 (by omega))
  suffices h : (∀ i ∈ (pertStage j).1, i < (pertStage j).2) ∧ 3 + j ≤ (pertStage j).2 from
    ⟨h.1, h.2, key j h⟩
  induction j with
  | zero => exact ⟨by simp [pertStage], le_rfl⟩
  | succ j ih =>
    have hg := (key j ih).1
    refine ⟨fun i hi => ?_, by simp only [pertStage]; omega⟩
    simp only [pertStage, Finset.mem_insert] at hi ⊢
    rcases hi with rfl | hi
    · omega
    · have := ih.1 i hi; omega

/-- The bounds of the stages increase. -/
theorem pertStage_snd_mono {j j' : ℕ} (h : j ≤ j') : (pertStage j).2 ≤ (pertStage j').2 := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ j' _ ih =>
    have := (pertStage_spec j').2.2.1
    simp only [pertStage]; omega

/-- The stages increase. -/
theorem pertStage_fst_mono {j j' : ℕ} (h : j ≤ j') : (pertStage j).1 ⊆ (pertStage j').1 := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ j' _ ih => exact ih.trans (Finset.subset_insert _ _)

/-- Below the perturbation chosen after stage `j`, `pertSet` agrees with stage `j`. -/
theorem mem_pertSet_iff {j i : ℕ} (hi : i < pertNext (pertStage j).1 (pertStage j).2) :
    i ∈ pertSet ↔ i ∈ (pertStage j).1 := by
  refine ⟨fun ⟨j', hj'⟩ => ?_, fun h => ⟨j, h⟩⟩
  rcases le_or_gt j' j with h | h
  · exact pertStage_fst_mono h hj'
  -- Indices added after stage `j` are at least `pertNext` of stage `j`.
  have key : ∀ d, ∀ i ∈ (pertStage (j + 1 + d)).1,
      i ∈ (pertStage j).1 ∨ pertNext (pertStage j).1 (pertStage j).2 ≤ i := by
    intro d
    induction d with
    | zero =>
      intro i hi
      simp only [pertStage, Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · exact Or.inr le_rfl
      · exact Or.inl hi
    | succ d ih =>
      intro i hi
      rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by omega] at hi
      simp only [pertStage, Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · have h1 := (pertStage_spec (j + 1 + d)).2.2.1
        have h2 := pertStage_snd_mono (show j + 1 ≤ j + 1 + d by omega)
        simp only [pertStage] at h2
        exact Or.inr (by omega)
      · exact ih i hi
  obtain ⟨d, rfl⟩ : ∃ d, j' = j + 1 + d := ⟨j' - j - 1, by omega⟩
  rcases key d i hj' with h' | h'
  · exact h'
  · omega

/-- Up to the perturbation chosen after stage `j`, `pertSeq pertSet` agrees with the sequence
of stage `j`. -/
theorem pertSeq_pertSet_eq {j m : ℕ} (hm : m ≤ pertNext (pertStage j).1 (pertStage j).2) :
    pertSeq pertSet m = pertSeq (pertStage j).1 m :=
  pertSeq_congr fun i hi => by
    rw [mem_pertSet_iff (j := j) (show i < _ by omega)]; rfl

/-- The perturbed sequence is strongly complete. -/
theorem pertSeq_pertSet_isAddStronglyCompleteNatSeq :
    IsAddStronglyCompleteNatSeq (pertSeq pertSet) := by
  intro n
  obtain ⟨hF, hkn, hkr, h100, A₀, hl, hc⟩ := pertStage_spec n
  set F := (pertStage n).1 with hFdef
  set k := (pertStage n).2 with hkdef
  set r := pertNext F k with hrdef
  have hag : ∀ m, m ≤ r → pertSeq pertSet m = pertSeq F m := fun m hm => pertSeq_pertSet_eq hm
  refine IsAddComplete.mono (A := Set.range fun m => pertSeq pertSet (k + m)) ?_ ?_
  · rintro _ ⟨m, rfl⟩
    exact ⟨k - n + m, by simp only; congr 1; omega⟩
  have hsumk : ∑ i ∈ Finset.range k, pertSeq pertSet i = ∑ i ∈ Finset.range k, pertSeq F i :=
    Finset.sum_congr rfl fun i hi => hag i (by have := Finset.mem_range.1 hi; omega)
  have hr1 : pertSeq pertSet (r - 1) = pertSeq F (r - 1) := hag _ (by omega)
  refine isAddComplete_of_forall_add_le (n₀ := 1) (pertSeq_strictMono _) (by omega)
    (show k ≤ r by omega) (A₀ := A₀) ?_ ?_
  · intro x hx1 hx2
    have hT : ∑ i ∈ Finset.Ico k r, pertSeq pertSet i = ∑ i ∈ Finset.Ico k r, pertSeq F i :=
      Finset.sum_congr rfl fun i hi => hag i (by have := Finset.mem_Ico.1 hi; omega)
    rw [icoSums_congr (B := pertSeq F) fun i _ hi => hag i (by omega)]
    exact hc x hx1 (hT ▸ hx2)
  · intro m hm
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have h1 := pertSeq_succ pertSet q
    have h2 := Finset.sum_range_add_sum_Ico (pertSeq pertSet) (show k ≤ q + 1 by omega)
    rw [Finset.sum_range_succ] at h2
    have h3 := two_mul_pertTerm_le pertSet q
    have h4 := pertSeq_mono pertSet (show 1 ≤ r - 1 by omega) (show r - 1 ≤ q by omega)
    omega

/-- Infinitely often `a (n + 1) / a n ≥ 9 / 5`. -/
theorem exists_le_nine_mul_pertSeq_pertSet (J : ℕ) :
    ∃ n, J ≤ n ∧ 9 * pertSeq pertSet n ≤ 5 * pertSeq pertSet (n + 1) := by
  obtain ⟨hF, hkn, hkr, h100, -⟩ := pertStage_spec J
  set N := pertNext (pertStage J).1 (pertStage J).2 with hN
  have hmem : N ∈ pertSet := ⟨J + 1, by simp [pertStage, hN]⟩
  have hnot : N - 1 ∉ pertSet := by
    rw [mem_pertSet_iff (show N - 1 < N by omega)]
    intro h
    have := hF _ h
    omega
  have h1 := two_mul_sub_le pertSet (show 3 ≤ N by omega) hmem hnot
  have h2 := pertSeq_mono pertSet (show 1 ≤ N - 1 by omega) (show N - 1 ≤ N by omega)
  have h3 : pertSeq pertSet (N - 1) = pertSeq (pertStage J).1 (N - 1) :=
    pertSeq_pertSet_eq (by omega)
  exact ⟨N, by omega, by omega⟩

/-- There is a sequence that is strictly increasing from index `1` on, with
`A 0 + ⋯ + A (m - 1) ≤ A (m + 1)` (so that removing infinitely many terms destroys completeness),
with `A (m + 1) / A m ≥ 6 / 5` for `m ≥ 3`, that is strongly complete, and with
`A (n + 1) / A n ≥ 9 / 5` for infinitely many `n`. This answers Erdős Problem 346. -/
theorem exists_frequently_nine_mul_le : ∃ A : ℕ → ℕ,
    StrictMono (fun i => A (1 + i)) ∧ (∀ m, ∑ i ∈ Finset.range m, A i ≤ A (m + 1)) ∧
    (∀ m, 3 ≤ m → 6 * A m ≤ 5 * A (m + 1)) ∧ IsAddStronglyCompleteNatSeq A ∧
    ∀ N, ∃ n, N ≤ n ∧ 9 * A n ≤ 5 * A (n + 1) :=
  ⟨pertSeq pertSet, pertSeq_strictMono _, sum_range_le_pertSeq _, fun _ hm => six_mul_le _ hm,
    pertSeq_pertSet_isAddStronglyCompleteNatSeq, exists_le_nine_mul_pertSeq_pertSet⟩

end Perturbed

end IsAddStronglyCompleteNatSeq
