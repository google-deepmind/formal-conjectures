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
# The Alon–Dubiner conjecture

Let $\mathsf{s}((\mathbb{Z}/n\mathbb{Z})^d)$ be the Erdős–Ginzburg–Ziv constant of
$(\mathbb{Z}/n\mathbb{Z})^d$: the least $t$ such that every sequence of $t$ elements contains a
zero-sum subsequence of length $n$. Alon and Dubiner asked whether there is an absolute constant
$C$ such that
$$\mathsf{s}((\mathbb{Z}/n\mathbb{Z})^d) \le C^d n$$
for all $d, n \ge 1$.

They proved the weaker bound $\mathsf{s}((\mathbb{Z}/n\mathbb{Z})^d) \le (C d \log d)^d n$. Harborth
gave the lower bound $2^d (n-1)+1$. A 2026 preprint of Han and Zhang claims a proof of the
exponential bound; the question is recorded here in the form asked by Alon and Dubiner.

*Reference:* [Alon–Dubiner 1995] N. Alon and M. Dubiner, *A lattice point problem and additive
number theory*, Combinatorica **15** (1995), 301–309.
-/

@[expose] public section

namespace AlonDubinerConjecture

/-- A sequence `f` has a zero-sum subsequence of length `n` if some `n` of its terms sum to `0`. -/
def HasZeroSumSubseq {d n m : ℕ} (f : Fin m → Fin d → ZMod n) : Prop :=
  ∃ s : Finset (Fin m), s.card = n ∧ ∑ i ∈ s, f i = 0

/-- The Erdős–Ginzburg–Ziv constant of `(Fin d → ZMod n)`: the least `t` such that every sequence
of length `t` has a zero-sum subsequence of length `n`. -/
noncomputable def egzConstant (d n : ℕ) : ℕ :=
  sInf {t : ℕ | ∀ f : Fin t → Fin d → ZMod n, HasZeroSumSubseq (n := n) f}

/-- If every sequence of length `t` has a zero-sum subsequence of length `n`, then so does every
longer sequence. -/
@[category API, AMS 11 20]
lemma hasZeroSumSubseq_mono {d n t t' : ℕ} (ht : t ≤ t')
    (h : ∀ f : Fin t → Fin d → ZMod n, HasZeroSumSubseq (n := n) f)
    (f : Fin t' → Fin d → ZMod n) : HasZeroSumSubseq (n := n) f := by
  let g : Fin t → Fin d → ZMod n := fun i => f (Fin.castLE ht i)
  obtain ⟨s, hs, hsum⟩ := h g
  refine ⟨s.map (Fin.castLEEmb ht), by simp [hs], ?_⟩
  rw [Finset.sum_map]
  convert hsum using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [g, Fin.castLEEmb]

/-- A sequence shorter than `n` has no zero-sum subsequence of length `n`. -/
@[category API, AMS 11 20]
lemma not_hasZeroSumSubseq_of_lt {d n m : ℕ} (hm : m < n)
    (f : Fin m → Fin d → ZMod n) : ¬ HasZeroSumSubseq (n := n) f := by
  rintro ⟨s, hs, -⟩
  have : s.card ≤ m := by simpa using Finset.card_le_univ s
  omega

/-- In `(ZMod n)^d`, `n` copies of any vector sum to zero. -/
@[category API, AMS 11 20]
lemma nsmul_eq_zero {d n : ℕ} (y : Fin d → ZMod n) : n • y = 0 := by
  ext j
  simp [nsmul_eq_mul]

/-- For `n ≥ 1`, some finite length forces a zero-sum subsequence of length `n`. -/
@[category API, AMS 11 20]
lemma egzSet_nonempty (d n : ℕ) (hn : 1 ≤ n) :
    {t : ℕ | ∀ f : Fin t → Fin d → ZMod n, HasZeroSumSubseq (n := n) f}.Nonempty := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨(n - 1) * Fintype.card (Fin d → ZMod n) + 1, ?_⟩
  intro f
  have hcard :
      Fintype.card (Fin d → ZMod n) * (n - 1) <
        Fintype.card (Fin ((n - 1) * Fintype.card (Fin d → ZMod n) + 1)) := by
    rw [Fintype.card_fin, mul_comm]
    exact Nat.lt_succ_self _
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := f) hcard
  obtain ⟨s, hs_sub, hs_card⟩ :=
    Finset.exists_subset_card_eq (s := {i | f i = y}) (n := n) (by omega)
  refine ⟨s, hs_card, ?_⟩
  have hconst : ∀ i ∈ s, f i = y := fun i hi => (Finset.mem_filter.mp (hs_sub hi)).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hs_card]
  exact nsmul_eq_zero y

/-- The Erdős–Ginzburg–Ziv constant is at least `n`. -/
@[category API, AMS 11 20]
lemma le_egzConstant (d n : ℕ) (hn : 1 ≤ n) : n ≤ egzConstant d n := by
  have hmem := csInf_mem (egzSet_nonempty d n hn)
  by_contra hlt
  have hlt' : egzConstant d n < n := Nat.lt_of_not_ge hlt
  exact not_hasZeroSumSubseq_of_lt hlt' (fun _ => 0) (hmem _)

/-- If some sequence of length `m` has no zero-sum subsequence of length `n`, then the constant is
larger than `m`. -/
@[category API, AMS 11 20]
lemma succ_le_egzConstant_of_exists {d n m : ℕ} (hn : 1 ≤ n)
    (h : ∃ f : Fin m → Fin d → ZMod n, ¬ HasZeroSumSubseq (n := n) f) :
    m + 1 ≤ egzConstant d n := by
  have hmem := csInf_mem (egzSet_nonempty d n hn)
  by_contra hlt
  have hle : egzConstant d n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
  obtain ⟨f, hf⟩ := h
  exact hf (hasZeroSumSubseq_mono hle hmem f)

/-- If every sequence of length `t` has a zero-sum subsequence of length `n`, then the constant is
at most `t`. -/
@[category API, AMS 11 20]
lemma egzConstant_le_of_forall {d n t : ℕ}
    (h : ∀ f : Fin t → Fin d → ZMod n, HasZeroSumSubseq (n := n) f) :
    egzConstant d n ≤ t :=
  csInf_le' h

/-- The number of indices in `Fin m` whose value is less than `k` is `k`, when `k ≤ m`. -/
@[category API, AMS 11 20]
lemma card_fin_val_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m => (i : ℕ) < k).card = k := by
  classical
  let e : Fin k ↪ Fin m := Fin.castLEEmb hk
  have himage :
      Finset.univ.filter (fun i : Fin m => (i : ℕ) < k) = Finset.univ.map e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [himage, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For every `d`, the constant of `(ZMod 1)^d` is `1`. -/
@[category test, AMS 11 20]
theorem egzConstant_one_right (d : ℕ) : egzConstant d 1 = 1 := by
  refine le_antisymm (egzConstant_le_of_forall ?_) (le_egzConstant d 1 (by omega))
  intro f
  refine ⟨Finset.univ, by simp, ?_⟩
  have hf : ∀ i : Fin 1, f i = 0 := fun _ => Subsingleton.elim _ _
  simp [hf]

/-- For every `n ≥ 1`, the constant of the trivial group `(ZMod n)^0` is `n`. -/
@[category test, AMS 11 20]
theorem egzConstant_zero_left (n : ℕ) (hn : 1 ≤ n) : egzConstant 0 n = n := by
  refine le_antisymm (egzConstant_le_of_forall ?_) (le_egzConstant 0 n hn)
  intro f
  refine ⟨Finset.univ, by simp, ?_⟩
  ext i
  exact i.elim0

/-- Every vector in `(ZMod 2)^d` has order dividing `2`. -/
@[category API, AMS 11 20]
lemma add_self_zmod_two {d : ℕ} (x : Fin d → ZMod 2) : x + x = 0 := by
  ext i
  have htwo : (2 : ZMod 2) = 0 := rfl
  calc
    x i + x i = (2 : ZMod 2) * x i := by ring
    _ = 0 := by rw [htwo, zero_mul]

/-- The constant of `(ZMod 2)^d` is `2^d + 1`. -/
@[category test, AMS 11 20]
theorem egzConstant_two_right (d : ℕ) : egzConstant d 2 = 2 ^ d + 1 := by
  have hcard : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine le_antisymm (egzConstant_le_of_forall ?_) ?_
  · intro f
    have hlt : Fintype.card (Fin d → ZMod 2) < Fintype.card (Fin (2 ^ d + 1)) := by
      rw [hcard, Fintype.card_fin]
      exact Nat.lt_succ_self _
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    refine ⟨{i, j}, by simp [hij], ?_⟩
    rw [Finset.sum_pair hij, heq]
    exact add_self_zmod_two (f j)
  · refine succ_le_egzConstant_of_exists (by omega) ?_
    let e : Fin (2 ^ d) ≃ (Fin d → ZMod 2) := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨e, ?_⟩
    rintro ⟨s, hs, hsum⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
    have hadd : e i + e j = 0 := by simpa [hij] using hsum
    have heq : e i = e j := by
      calc
        e i = e i + (e j + e j) := by rw [add_self_zmod_two, add_zero]
        _ = (e i + e j) + e j := by abel
        _ = e j := by rw [hadd, zero_add]
    exact hij (e.injective heq)

/-- The sequence of `n - 1` zeros followed by `n - 1` ones in `ZMod n`. -/
def cyclicLowerSeq (n : ℕ) : Fin (2 * n - 2) → Fin 1 → ZMod n :=
  fun i _ => if (i : ℕ) < n - 1 then 0 else 1

/-- For every `n ≥ 1`, the constant of `ZMod n` is at least `2n - 1`. -/
@[category test, AMS 11 20]
theorem egzConstant_one_left_ge (n : ℕ) (hn : 1 ≤ n) : 2 * n - 1 ≤ egzConstant 1 n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num [egzConstant_one_right]
  · have : NeZero n := ⟨by omega⟩
    have : Fact (1 < n) := ⟨hn2⟩
    have hlen : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    rw [← hlen]
    refine succ_le_egzConstant_of_exists hn ?_
    refine ⟨cyclicLowerSeq n, ?_⟩
    rintro ⟨s, hs, hsum⟩
    have hsum0 : ∑ i ∈ s, cyclicLowerSeq n i 0 = 0 := by
      simpa using congrFun hsum 0
    let ones := s.filter fun i => cyclicLowerSeq n i 0 = 1
    let zeros := s.filter fun i => cyclicLowerSeq n i 0 = 0
    have hvals : ∀ i, cyclicLowerSeq n i 0 = 0 ∨ cyclicLowerSeq n i 0 = 1 := by
      intro i
      simp only [cyclicLowerSeq]
      split_ifs <;> simp
    have hcover : zeros ∪ ones = s := by
      ext i
      simp only [zeros, ones, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, -⟩ | ⟨hi, -⟩) <;> exact hi
      · intro hi
        rcases hvals i with h0 | h1
        · exact Or.inl ⟨hi, h0⟩
        · exact Or.inr ⟨hi, h1⟩
    have hdisj : Disjoint zeros ones :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 => by
        rw [h0] at h1
        exact zero_ne_one h1
    have hsum_ones : ∑ i ∈ s, cyclicLowerSeq n i 0 = (ones.card : ZMod n) := by
      rw [← hcover, Finset.sum_union hdisj]
      have hz : ∑ i ∈ zeros, cyclicLowerSeq n i 0 = 0 :=
        Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
      have ho : ∑ i ∈ ones, cyclicLowerSeq n i 0 = (ones.card : ZMod n) := by
        rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const,
          nsmul_one]
      rw [hz, ho, zero_add]
    have hones_le : ones.card ≤ n - 1 := by
      have hsub : ones ⊆ Finset.univ.filter fun i : Fin (2 * n - 2) => ¬ (i : ℕ) < n - 1 := by
        intro i hi
        have h1 : cyclicLowerSeq n i 0 = 1 := (Finset.mem_filter.mp hi).2
        simp only [cyclicLowerSeq] at h1
        split_ifs at h1 with hlt
        · exact (zero_ne_one h1).elim
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hcard_not :
          (Finset.univ.filter fun i : Fin (2 * n - 2) => ¬ (i : ℕ) < n - 1).card = n - 1 := by
        have hsplit :=
          Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 * n - 2)))) (fun i => (i : ℕ) < n - 1)
        have hlt : (Finset.univ.filter fun i : Fin (2 * n - 2) => (i : ℕ) < n - 1).card = n - 1 :=
          card_fin_val_lt (by omega)
        have huniv : (Finset.univ : Finset (Fin (2 * n - 2))).card = 2 * n - 2 := by simp
        omega
      exact (Finset.card_le_card hsub).trans_eq hcard_not
    have hzeros_le : zeros.card ≤ n - 1 := by
      have hsub : zeros ⊆ Finset.univ.filter fun i : Fin (2 * n - 2) => (i : ℕ) < n - 1 := by
        intro i hi
        have h0 : cyclicLowerSeq n i 0 = 0 := (Finset.mem_filter.mp hi).2
        simp only [cyclicLowerSeq] at h0
        split_ifs at h0 with hlt
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        · exact (one_ne_zero h0).elim
      exact (Finset.card_le_card hsub).trans_eq (card_fin_val_lt (by omega))
    have hcard_s : zeros.card + ones.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hcover, hs]
    have hones_pos : 1 ≤ ones.card := by omega
    have hones_lt : ones.card < n := by omega
    have hzero : (ones.card : ZMod n) = 0 := by rw [← hsum_ones, hsum0]
    have hdvd : n ∣ ones.card := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have : ones.card = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hones_lt
    omega

/-- The `{0,1}`-vector in `(ZMod n)^d` attached to a vector in `(ZMod 2)^d`. -/
def lift01 {d n : ℕ} (v : Fin d → ZMod 2) : Fin d → ZMod n :=
  fun i => (v i).val

/-- The cardinality of `(ZMod 2)^d`. -/
@[category API, AMS 11 20]
lemma card_zmod_two_fun (d : ℕ) : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- An enumeration of `(ZMod 2)^d`. -/
noncomputable def cubeEnum (d : ℕ) : Fin (2 ^ d) ≃ (Fin d → ZMod 2) :=
  (Fintype.equivFinOfCardEq (card_zmod_two_fun d)).symm

/-- The block index of a Harborth position. -/
def harborthIndex (d n : ℕ) (_hn : 2 ≤ n) (k : Fin (2 ^ d * (n - 1))) : Fin (2 ^ d) :=
  ⟨k / (n - 1), Nat.div_lt_of_lt_mul (by simpa [mul_comm] using k.isLt)⟩

/-- Harborth's sequence: `n - 1` copies of each `{0,1}`-vector. -/
noncomputable def harborthSeq (d n : ℕ) (hn : 2 ≤ n) :
    Fin (2 ^ d * (n - 1)) → Fin d → ZMod n :=
  fun k => lift01 (cubeEnum d (harborthIndex d n hn k))

/-- Each coordinate of a Harborth term is `0` or `1`. -/
@[category API, AMS 11 20]
lemma harborthSeq_coord {d n : ℕ} (hn : 2 ≤ n) (k : Fin (2 ^ d * (n - 1))) (j : Fin d) :
    harborthSeq d n hn k j = 0 ∨ harborthSeq d n hn k j = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hval : (cubeEnum d (harborthIndex d n hn k) j).val ≤ 1 := by
    have := ZMod.val_lt (cubeEnum d (harborthIndex d n hn k) j)
    omega
  have : (cubeEnum d (harborthIndex d n hn k) j).val = 0 ∨
      (cubeEnum d (harborthIndex d n hn k) j).val = 1 := by omega
  rcases this with h | h <;> simp [harborthSeq, lift01, h]

/-- `lift01` is injective when `n ≥ 2`. -/
@[category API, AMS 11 20]
lemma lift01_injective {d n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (lift01 (d := d) (n := n)) := by
  have : NeZero n := ⟨by omega⟩
  intro u v huv
  funext i
  have hcast : ((u i).val : ZMod n) = ((v i).val : ZMod n) := congrFun huv i
  have hu : (u i).val < n := lt_of_lt_of_le (ZMod.val_lt _) (by omega)
  have hv : (v i).val < n := lt_of_lt_of_le (ZMod.val_lt _) (by omega)
  have hval : (u i).val = (v i).val := by
    have := congrArg ZMod.val hcast
    rwa [ZMod.val_cast_of_lt hu, ZMod.val_cast_of_lt hv] at this
  exact ZMod.val_injective 2 hval

/-- Equal Harborth terms come from the same block. -/
@[category API, AMS 11 20]
lemma harborthIndex_eq_of_eq {d n : ℕ} (hn : 2 ≤ n)
    {k k' : Fin (2 ^ d * (n - 1))}
    (h : harborthSeq d n hn k = harborthSeq d n hn k') :
    harborthIndex d n hn k = harborthIndex d n hn k' := by
  have hlift : lift01 (cubeEnum d (harborthIndex d n hn k)) =
      lift01 (cubeEnum d (harborthIndex d n hn k')) := h
  have := (cubeEnum d).injective (lift01_injective hn hlift)
  exact this

/-- Each Harborth block has size `n - 1`. -/
@[category API, AMS 11 20]
lemma harborth_fiber_card_le {d n : ℕ} (hn : 2 ≤ n)
    (a : Fin (2 ^ d * (n - 1))) :
    (Finset.univ.filter fun k : Fin (2 ^ d * (n - 1)) =>
      harborthSeq d n hn k = harborthSeq d n hn a).card ≤ n - 1 := by
  have hnpos : 0 < n - 1 := by omega
  let fiber := Finset.univ.filter fun k : Fin (2 ^ d * (n - 1)) =>
    harborthSeq d n hn k = harborthSeq d n hn a
  have hsub : fiber ⊆ Finset.univ.filter fun k =>
      harborthIndex d n hn k = harborthIndex d n hn a := by
    intro k hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, harborthIndex_eq_of_eq hn (Finset.mem_filter.mp hk).2⟩
  have hmod : Set.InjOn (fun k : Fin (2 ^ d * (n - 1)) => (k : ℕ) % (n - 1))
      (Finset.univ.filter fun k => harborthIndex d n hn k = harborthIndex d n hn a) := by
    intro x hx y hy hxy
    have hx' : (x : ℕ) / (n - 1) = (a : ℕ) / (n - 1) :=
      congrArg Fin.val (Finset.mem_filter.mp hx).2
    have hy' : (y : ℕ) / (n - 1) = (a : ℕ) / (n - 1) :=
      congrArg Fin.val (Finset.mem_filter.mp hy).2
    apply Fin.ext
    calc
      (x : ℕ) = (n - 1) * ((x : ℕ) / (n - 1)) + (x : ℕ) % (n - 1) :=
        (Nat.div_add_mod _ _).symm
      _ = (n - 1) * ((y : ℕ) / (n - 1)) + (y : ℕ) % (n - 1) := by
        rw [hx', hy']
        exact congrArg (fun r => (n - 1) * ((a : ℕ) / (n - 1)) + r) hxy
      _ = (y : ℕ) := Nat.div_add_mod _ _
  have hblock :
      (Finset.univ.filter fun k : Fin (2 ^ d * (n - 1)) =>
        harborthIndex d n hn k = harborthIndex d n hn a).card ≤ n - 1 := by
    rw [← Finset.card_image_of_injOn hmod]
    refine (Finset.card_le_card ?_).trans_eq (Finset.card_range (n - 1))
    intro r hr
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hnpos)
  exact (Finset.card_le_card hsub).trans hblock

/-- If `n` Harborth terms sum to zero, they are all equal. -/
@[category API, AMS 11 20]
lemma harborth_zero_sum_eq {d n : ℕ} (hn : 2 ≤ n)
    {s : Finset (Fin (2 ^ d * (n - 1)))} (hs : s.card = n)
    (hsum : ∑ i ∈ s, harborthSeq d n hn i = 0) :
    ∀ a ∈ s, ∀ b ∈ s, harborthSeq d n hn a = harborthSeq d n hn b := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  intro a ha b hb
  funext j
  have hcoord : ∑ i ∈ s, harborthSeq d n hn i j = 0 := by
    simpa using congrFun hsum j
  let ones := s.filter fun i => harborthSeq d n hn i j = 1
  let zeros := s.filter fun i => harborthSeq d n hn i j = 0
  have hcover : zeros ∪ ones = s := by
    ext i
    simp only [zeros, ones, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, -⟩ | ⟨hi, -⟩) <;> exact hi
    · intro hi
      rcases harborthSeq_coord hn i j with h0 | h1
      · exact Or.inl ⟨hi, h0⟩
      · exact Or.inr ⟨hi, h1⟩
  have hdisj : Disjoint zeros ones :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 => by
      rw [h0] at h1
      exact zero_ne_one h1
  have hsum_ones : ∑ i ∈ s, harborthSeq d n hn i j = (ones.card : ZMod n) := by
    rw [← hcover, Finset.sum_union hdisj]
    have hz : ∑ i ∈ zeros, harborthSeq d n hn i j = 0 :=
      Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
    have ho : ∑ i ∈ ones, harborthSeq d n hn i j = (ones.card : ZMod n) := by
      rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_one]
    rw [hz, ho, zero_add]
  have hcard_le : ones.card ≤ n := by
    have := Finset.card_filter_le s fun i => harborthSeq d n hn i j = 1
    simpa [ones, hs] using this
  have hcast : (ones.card : ZMod n) = 0 := by rw [← hsum_ones, hcoord]
  have hdvd : n ∣ ones.card := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcases : ones.card = 0 ∨ ones.card = n := by
    obtain ⟨t, ht⟩ := hdvd
    have ht_le : t ≤ 1 := by
      have : t * n ≤ n := by
        rw [mul_comm, ← ht]
        exact hcard_le
      nlinarith
    interval_cases t <;> simp [ht]
  rcases harborthSeq_coord hn a j with ha0 | ha1 <;>
    rcases harborthSeq_coord hn b j with hb0 | hb1
  · rw [ha0, hb0]
  · have hpos : 1 ≤ ones.card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hb1⟩⟩
    have hlt : ones.card < n := by
      have hzpos : 1 ≤ zeros.card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, ha0⟩⟩
      have := Finset.card_union_of_disjoint hdisj
      rw [hcover, hs] at this
      omega
    rcases hcases with h0 | hncard <;> omega
  · have hpos : 1 ≤ ones.card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, ha1⟩⟩
    have hlt : ones.card < n := by
      have hzpos : 1 ≤ zeros.card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hb0⟩⟩
      have := Finset.card_union_of_disjoint hdisj
      rw [hcover, hs] at this
      omega
    rcases hcases with h0 | hncard <;> omega
  · rw [ha1, hb1]

/-- Harborth's lower bound: `2^d (n - 1) + 1 ≤ s((ZMod n)^d)`. -/
@[category test, AMS 11 20]
theorem harborth_lower_bound (d n : ℕ) (hn : 1 ≤ n) :
    2 ^ d * (n - 1) + 1 ≤ egzConstant d n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [egzConstant_one_right]
    norm_num
  · have hn2' : 2 ≤ n := hn2
    refine succ_le_egzConstant_of_exists hn ?_
    refine ⟨harborthSeq d n hn2', ?_⟩
    rintro ⟨s, hs, hsum⟩
    have heq := harborth_zero_sum_eq hn2' hs hsum
    obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    have hsub : s ⊆ Finset.univ.filter fun k =>
        harborthSeq d n hn2' k = harborthSeq d n hn2' a := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq i hi a ha⟩
    have := (Finset.card_le_card hsub).trans (harborth_fiber_card_le hn2' a)
    omega

/--
Alon–Dubiner conjecture. There is an absolute constant `C` such that
`s((ZMod n)^d) ≤ C^d n` for all `d, n ≥ 1`.
-/
@[category research open, AMS 11 20]
theorem alon_dubiner_conjecture :
    ∃ C : ℕ, ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → egzConstant d n ≤ C ^ d * n := by
  sorry

end AlonDubinerConjecture
