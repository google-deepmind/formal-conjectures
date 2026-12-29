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

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Nat

section GreedyGeometricBlock

variable (r : ℕ) (stopFn : ℕ → ℕ)

/-- Every element of a list of natural numbers is at most the sum of the list. -/
private lemma le_list_sum_of_mem {m : ℕ} {xs : List ℕ} (hmem : m ∈ xs) : m ≤ xs.sum := by
  induction xs with
  | nil => cases hmem
  | cons a t ih =>
    simp only [List.mem_cons, List.sum_cons] at hmem ⊢
    rcases hmem with rfl | ht
    · omega
    · have := ih ht; omega

/-- Every finite list of natural numbers misses some positive natural number. -/
private lemma exists_pos_not_mem (xs : List ℕ) : ∃ m : ℕ, 0 < m ∧ m ∉ xs := by
  refine ⟨xs.sum + 1, Nat.succ_pos _, ?_⟩
  intro hmem
  have hle : xs.sum + 1 ≤ xs.sum := le_list_sum_of_mem hmem
  omega

/-- The least positive natural number not appearing in `xs`. -/
private noncomputable def leastMissingList (xs : List ℕ) : ℕ :=
  Nat.find (exists_pos_not_mem xs)

private lemma leastMissingList_pos (xs : List ℕ) : 0 < leastMissingList xs :=
  (Nat.find_spec (exists_pos_not_mem xs)).1

private lemma leastMissingList_not_mem (xs : List ℕ) : leastMissingList xs ∉ xs :=
  (Nat.find_spec (exists_pos_not_mem xs)).2

private lemma leastMissingList_le (xs : List ℕ) {m : ℕ} (hm : 0 < m) (hnot : m ∉ xs) :
    leastMissingList xs ≤ m :=
  Nat.find_min' (exists_pos_not_mem xs) ⟨hm, hnot⟩

/-- A single geometric block `[s, s * r, ..., s * r ^ e]`. -/
private def geomBlock (s e : ℕ) : List ℕ :=
  (List.range (e + 1)).map fun j => s * r ^ j

private lemma geomBlock_length (s e : ℕ) : (geomBlock r s e).length = e + 1 := by
  simp [geomBlock]

/-- History list accumulated before block `k`. -/
private noncomputable def greedyHist : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let xs := greedyHist k
    let s := leastMissingList xs
    xs ++ geomBlock r s (stopFn s)

/-- The seed selected at block `k`. -/
private noncomputable def greedySeed (k : ℕ) : ℕ :=
  leastMissingList (greedyHist r stopFn k)

/-- The stopping exponent selected at block `k`. -/
private noncomputable def greedyStop (k : ℕ) : ℕ :=
  stopFn (greedySeed r stopFn k)

/-- The starting index of block `k`. -/
private noncomputable def greedyBoundary (k : ℕ) : ℕ :=
  (greedyHist r stopFn k).length

private lemma greedyBoundary_zero : greedyBoundary r stopFn 0 = 0 := rfl

private lemma greedyBoundary_succ (k : ℕ) :
    greedyBoundary r stopFn (k + 1) =
      greedyBoundary r stopFn k + greedyStop r stopFn k + 1 := by
  simp only [greedyBoundary, greedyHist, List.length_append, geomBlock_length,
    greedyStop, greedySeed]
  omega

private lemma greedyBoundary_strictMono : StrictMono (greedyBoundary r stopFn) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [greedyBoundary_succ]
  omega

private lemma exists_lt_greedyBoundary (n : ℕ) : ∃ k : ℕ, n < greedyBoundary r stopFn (k + 1) := by
  refine ⟨n, ?_⟩
  have hge : ∀ m, m ≤ greedyBoundary r stopFn m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      rw [greedyBoundary_succ]
      omega
  have := hge (n + 1)
  omega

/-- The unique block index `k` such that `boundary k ≤ n < boundary (k + 1)`. -/
private noncomputable def blockOf (n : ℕ) : ℕ :=
  Nat.find (exists_lt_greedyBoundary r stopFn n)

private lemma lt_greedyBoundary_succ_blockOf (n : ℕ) :
    n < greedyBoundary r stopFn (blockOf r stopFn n + 1) :=
  Nat.find_spec (exists_lt_greedyBoundary r stopFn n)

private lemma greedyBoundary_blockOf_le (n : ℕ) :
    greedyBoundary r stopFn (blockOf r stopFn n) ≤ n := by
  cases h : blockOf r stopFn n with
  | zero => simp [greedyBoundary_zero]
  | succ m =>
    have hnot := Nat.find_min (exists_lt_greedyBoundary r stopFn n) (show m < blockOf r stopFn n by omega)
    omega

private lemma blockOf_eq_of_bounds {n k : ℕ}
    (hlo : greedyBoundary r stopFn k ≤ n)
    (hhi : n < greedyBoundary r stopFn (k + 1)) :
    blockOf r stopFn n = k := by
  have h1 : blockOf r stopFn n ≤ k := Nat.find_min' (exists_lt_greedyBoundary r stopFn n) hhi
  by_contra hne
  have hlt : blockOf r stopFn n < k := lt_of_le_of_ne h1 hne
  have hle : blockOf r stopFn n + 1 ≤ k := hlt
  have hmono := (greedyBoundary_strictMono r stopFn).monotone hle
  have hspec := lt_greedyBoundary_succ_blockOf r stopFn n
  omega

/-- The total greedy geometric-block sequence. -/
private noncomputable def greedySeq (n : ℕ) : ℕ :=
  let k := blockOf r stopFn n
  greedySeed r stopFn k * r ^ (n - greedyBoundary r stopFn k)

private lemma greedySeq_block_apply (k j : ℕ) (hj : j ≤ greedyStop r stopFn k) :
    greedySeq r stopFn (greedyBoundary r stopFn k + j) = greedySeed r stopFn k * r ^ j := by
  have hlo : greedyBoundary r stopFn k ≤ greedyBoundary r stopFn k + j := Nat.le_add_right _ _
  have hhi : greedyBoundary r stopFn k + j < greedyBoundary r stopFn (k + 1) := by
    rw [greedyBoundary_succ]; omega
  simp only [greedySeq, blockOf_eq_of_bounds r stopFn hlo hhi, Nat.add_sub_cancel_left]

private lemma greedyHist_getElem?_eq (k i : ℕ) (hi : i < greedyBoundary r stopFn k) :
    (greedyHist r stopFn k)[i]? = some (greedySeq r stopFn i) := by
  induction k with
  | zero => simp [greedyBoundary_zero] at hi
  | succ k ih =>
    by_cases hik : i < greedyBoundary r stopFn k
    · have hlen : i < (greedyHist r stopFn k).length := hik
      simp only [greedyHist]
      rw [List.getElem?_append_left hlen]
      exact ih hik
    · have hge : greedyBoundary r stopFn k ≤ i := Nat.le_of_not_lt hik
      have hlen : (greedyHist r stopFn k).length ≤ i := hge
      have hsub_lt : i - greedyBoundary r stopFn k < greedyStop r stopFn k + 1 := by
        rw [greedyBoundary_succ] at hi; omega
      have hsub_le : i - greedyBoundary r stopFn k ≤ greedyStop r stopFn k := by omega
      have hblk : blockOf r stopFn i = k := blockOf_eq_of_bounds r stopFn hge hi
      simp only [greedyHist]
      rw [List.getElem?_append_right hlen]
      simp only [greedyBoundary, greedyStop, greedySeed] at hsub_lt hblk ⊢
      rw [geomBlock, List.getElem?_map, List.getElem?_range hsub_lt]
      simp only [Option.map_some, greedySeq, hblk, greedySeed, greedyBoundary]

private lemma mem_greedyHist_iff (k m : ℕ) :
    m ∈ greedyHist r stopFn k ↔ ∃ i < greedyBoundary r stopFn k, greedySeq r stopFn i = m := by
  constructor
  · intro hmem
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    have hget : (greedyHist r stopFn k)[i]? = some m := by
      rw [List.getElem?_eq_getElem hi, heq]
    have hseq := greedyHist_getElem?_eq r stopFn k i hi
    rw [hseq] at hget
    exact ⟨i, hi, Option.some.inj hget⟩
  · rintro ⟨i, hi, rfl⟩
    have hget := greedyHist_getElem?_eq r stopFn k i hi
    exact List.mem_of_getElem? hget

private lemma greedySeed_strictMono : StrictMono (greedySeed r stopFn) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hnot_succ : greedySeed r stopFn (k + 1) ∉ greedyHist r stopFn (k + 1) :=
    leastMissingList_not_mem _
  have hpos_succ : 0 < greedySeed r stopFn (k + 1) := leastMissingList_pos _
  have hnot_k : greedySeed r stopFn (k + 1) ∉ greedyHist r stopFn k := by
    intro hmem
    exact hnot_succ (List.mem_append_left _ hmem)
  have hle : greedySeed r stopFn k ≤ greedySeed r stopFn (k + 1) :=
    leastMissingList_le _ hpos_succ hnot_k
  have hne : greedySeed r stopFn k ≠ greedySeed r stopFn (k + 1) := by
    intro heq
    have hmem : greedySeed r stopFn k ∈ greedyHist r stopFn (k + 1) := by
      rw [mem_greedyHist_iff]
      refine ⟨greedyBoundary r stopFn k, ?_, ?_⟩
      · rw [greedyBoundary_succ]; omega
      · simpa using greedySeq_block_apply r stopFn k 0 (Nat.zero_le _)
    rw [heq] at hmem
    exact hnot_succ hmem
  exact lt_of_le_of_ne hle hne

/--
For any multiplier `r ≥ 2` and any block-stopping length function `stopFn : ℕ → ℕ`, the greedy
geometric-block sequence that repeatedly takes the least missing positive integer `s` and emits
`s, s * r, ..., s * r ^ (stopFn s)` is a bijection from `ℕ` onto `ℕ_{> 0}` (i.e. a permutation of
the positive integers).
-/
theorem exists_greedyGeometricBlock_perm (hr : 2 ≤ r) :
    ∃ (a boundary stop : ℕ → ℕ),
      boundary 0 = 0 ∧
      (∀ k,
        let start := boundary k
        let seed := a start
        (0 < seed ∧ (∀ i < start, a i ≠ seed) ∧
          ∀ v, 0 < v → (∀ i < start, a i ≠ v) → seed ≤ v) ∧
        stop k = stopFn seed ∧
        (∀ j ≤ stop k, a (start + j) = seed * r ^ j) ∧
        boundary (k + 1) = start + stop k + 1) ∧
      Function.Injective a ∧
      ∀ m, 0 < m → ∃ n, a n = m := by
  refine ⟨greedySeq r stopFn, greedyBoundary r stopFn, greedyStop r stopFn,
    greedyBoundary_zero r stopFn, ?_, ?_, ?_⟩
  · intro k
    have hseed_eq : greedySeq r stopFn (greedyBoundary r stopFn k) = greedySeed r stopFn k := by
      simpa using greedySeq_block_apply r stopFn k 0 (Nat.zero_le _)
    refine ⟨?_, ?_, ?_, greedyBoundary_succ r stopFn k⟩
    · rw [hseed_eq]
      refine ⟨leastMissingList_pos _, ?_, ?_⟩
      · intro i hi heq
        have hmem : greedySeed r stopFn k ∈ greedyHist r stopFn k :=
          (mem_greedyHist_iff r stopFn k _).mpr ⟨i, hi, heq⟩
        exact leastMissingList_not_mem _ hmem
      · intro v hv hmiss
        apply leastMissingList_le _ hv
        intro hmem
        obtain ⟨i, hi, heq⟩ := (mem_greedyHist_iff r stopFn k v).mp hmem
        exact hmiss i hi heq
    · rw [hseed_eq]; rfl
    · intro j hj
      rw [hseed_eq]
      exact greedySeq_block_apply r stopFn k j hj
  · -- Injectivity
    intro i₁ i₂ heq
    set k₁ := blockOf r stopFn i₁
    set k₂ := blockOf r stopFn i₂
    set j₁ := i₁ - greedyBoundary r stopFn k₁
    set j₂ := i₂ - greedyBoundary r stopFn k₂
    have hlo₁ : greedyBoundary r stopFn k₁ ≤ i₁ := greedyBoundary_blockOf_le r stopFn i₁
    have hhi₁ : i₁ < greedyBoundary r stopFn (k₁ + 1) := lt_greedyBoundary_succ_blockOf r stopFn i₁
    have hlo₂ : greedyBoundary r stopFn k₂ ≤ i₂ := greedyBoundary_blockOf_le r stopFn i₂
    have hhi₂ : i₂ < greedyBoundary r stopFn (k₂ + 1) := lt_greedyBoundary_succ_blockOf r stopFn i₂
    have hj₁_le : j₁ ≤ greedyStop r stopFn k₁ := by
      rw [greedyBoundary_succ] at hhi₁; omega
    have hj₂_le : j₂ ≤ greedyStop r stopFn k₂ := by
      rw [greedyBoundary_succ] at hhi₂; omega
    have hval : greedySeed r stopFn k₁ * r ^ j₁ = greedySeed r stopFn k₂ * r ^ j₂ := heq
    have hr_pos : 0 < r := by omega
    by_cases hk : k₁ = k₂
    · have hj_eq : j₁ = j₂ := by
        rw [hk] at hval
        have hs_pos : 0 < greedySeed r stopFn k₂ := leastMissingList_pos _
        have hpow : r ^ j₁ = r ^ j₂ := Nat.eq_of_mul_eq_mul_left hs_pos hval
        exact Nat.pow_right_injective hr hpow
      have hbd : greedyBoundary r stopFn k₁ = greedyBoundary r stopFn k₂ := by rw [hk]
      omega
    · -- WLOG k₁ < k₂ by symmetry
      have hcontra : ∀ {a b ja jb : ℕ}, a < b → ja ≤ greedyStop r stopFn a →
          greedySeed r stopFn a * r ^ ja = greedySeed r stopFn b * r ^ jb → False := by
        intro a b ja jb hab hja hmul
        have hs_lt : greedySeed r stopFn a < greedySeed r stopFn b :=
          greedySeed_strictMono r stopFn hab
        rcases le_or_gt jb ja with hle | hgt
        · -- `seed b = seed a * r ^ (ja - jb)` already appeared in block `a`!
          have hd_le : ja - jb ≤ greedyStop r stopFn a := Nat.le_trans (Nat.sub_le ja jb) hja
          have hpow_split : r ^ ja = r ^ (ja - jb) * r ^ jb := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          rw [hpow_split, ← mul_assoc] at hmul
          have hsb : greedySeed r stopFn a * r ^ (ja - jb) = greedySeed r stopFn b :=
            Nat.eq_of_mul_eq_mul_right (pow_pos hr_pos jb) hmul
          have hidx_lt : greedyBoundary r stopFn a + (ja - jb) < greedyBoundary r stopFn b := by
            have hstep : greedyBoundary r stopFn a + (ja - jb) < greedyBoundary r stopFn (a + 1) := by
              rw [greedyBoundary_succ]; omega
            have hmono := (greedyBoundary_strictMono r stopFn).monotone (show a + 1 ≤ b by omega)
            omega
          have hmem : greedySeed r stopFn b ∈ greedyHist r stopFn b := by
            rw [mem_greedyHist_iff]
            refine ⟨greedyBoundary r stopFn a + (ja - jb), hidx_lt, ?_⟩
            rw [greedySeq_block_apply r stopFn a (ja - jb) hd_le, hsb]
          exact leastMissingList_not_mem _ hmem
        · -- `seed a = seed b * r ^ (jb - ja) > seed b`, contradicting `seed a < seed b`!
          have hpow_split : r ^ jb = r ^ (jb - ja) * r ^ ja := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt)]
          rw [hpow_split, ← mul_assoc] at hmul
          have hsa : greedySeed r stopFn a = greedySeed r stopFn b * r ^ (jb - ja) :=
            Nat.eq_of_mul_eq_mul_right (pow_pos hr_pos ja) hmul
          have hpow_ge : 2 ≤ r ^ (jb - ja) := by
            have h1 : 1 ≤ jb - ja := Nat.sub_pos_of_lt hgt
            calc
              2 ≤ r := hr
              _ = r ^ 1 := (pow_one r).symm
              _ ≤ r ^ (jb - ja) := Nat.pow_le_pow_right hr_pos h1
          have hsb_pos : 0 < greedySeed r stopFn b := leastMissingList_pos _
          nlinarith
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · exact False.elim (hcontra hlt hj₁_le hval)
      · exact False.elim (hcontra hgt hj₂_le hval.symm)
  · -- Surjectivity onto positive integers
    intro m hm
    have hseed_ge : ∀ k, k + 1 ≤ greedySeed r stopFn k := by
      intro k
      induction k with
      | zero => exact leastMissingList_pos _
      | succ k ih =>
        have hlt := greedySeed_strictMono r stopFn (show k < k + 1 by omega)
        omega
    have hlt : m < greedySeed r stopFn m := by
      have := hseed_ge m; omega
    by_contra hnone
    have hnot : m ∉ greedyHist r stopFn m := by
      intro hmem
      obtain ⟨i, _, rfl⟩ := (mem_greedyHist_iff r stopFn m m).mp hmem
      exact hnone ⟨i, rfl⟩
    have hle : greedySeed r stopFn m ≤ m := leastMissingList_le _ hm hnot
    omega

end GreedyGeometricBlock

end Nat
