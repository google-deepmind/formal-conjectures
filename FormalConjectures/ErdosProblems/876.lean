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
# Erdős Problem 876

*References:*
- [erdosproblems.com/876](https://www.erdosproblems.com/876)
- [Er62c] Erdős, P., *Some remarks on number theory. III* (in Hungarian). Mat. Lapok 13 (1962),
  28-38. [PDF](https://www.renyi.hu/~p_erdos/1962-22.pdf)
- [Er75b] Erdős, P., *Problems and results in combinatorial number theory*. Journées Arithmétiques
  de Bordeaux (Conf., Univ. Bordeaux, 1974), Astérisque 24-25 (1975), 295-310.
  [PDF](https://www.renyi.hu/~p_erdos/1975-30.pdf)
- [Er77c] Erdős, P., *Problems and results on combinatorial number theory. III*. Number theory day
  (Proc. Conf., Rockefeller Univ., New York, 1976), Lecture Notes in Math. 626 (1977), 43-72.
  [PDF](https://www.renyi.hu/~p_erdos/1977-27.pdf)
- [Er98] Erdős, P., *Some of my new and almost new problems and results in combinatorial number
  theory*. Number theory (Eger, 1996) (1998), 169-180.
- [DEM99] Deshouillers, J.-M., Erdős, P. and Melfi, G., *On a question about sum-free sequences*.
  Discrete Math. 200 (1999), 49-54.
- [LeOS77] Levine, E. and O'Sullivan, J., *An upper estimate for the reciprocal sum of a sum-free
  sequence*. Acta Arith. 34 (1977), 9-24.
- [Ab87] Abbott, H. L., *On sum-free sequences*. Acta Arith. 48 (1987), 93-96.

See also [erdosproblems.com/790](https://www.erdosproblems.com/790).
-/

@[expose] public section

open Filter

namespace Erdos876

/-- `A` is *sum-free* in the sense of Erdős: its elements are positive and no element is a sum of
distinct smaller elements of `A`. The condition `0 < a` fits $A\subset\mathbb{N}$ with
$\mathbb{N}=\{1,2,\ldots\}$ and makes the empty sum $0$ harmless. A single smaller element cannot
equal `a`, so only sums of $r\geq 2$ elements matter. This differs from the usual `IsSumFree`:
sums of any number of distinct smaller elements are forbidden, but $a=b+b$ is allowed. -/
def IsSubsetSumFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, 0 < a ∧ a ∉ subsetSums (A ∩ Set.Iio a)

/-- For an infinite set `A = {a₁ < a₂ < ⋯}`, `Nat.nth (· ∈ A) k` is $a_{k+1}$, because the
enumeration starts at index `0`. Hence `gap A n` is $a_{n+1}-a_n$ for $n\geq 1$. The value at
`n = 0` is junk and is never used, since the statements below only concern large `n`. -/
noncomputable def gap (A : Set ℕ) (n : ℕ) : ℕ :=
  Nat.nth (· ∈ A) n - Nat.nth (· ∈ A) (n - 1)

/-- `maxRecipSum` is the supremum of $\sum_{a\in A}1/a$ over infinite sum-free sets `A`. Only
convergent sums are taken (`HasSum`), so no junk value occurs. The set of values is nonempty (the
powers of $2$ give $2$) and bounded above by $103$ [Er62c], so `sSup` is the true supremum, which
may or may not be attained. -/
noncomputable def maxRecipSum : ℝ :=
  sSup {s : ℝ | ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
    HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s}

/-- The set `{1, 2, 3}` is not sum-free, since $3=1+2$. -/
@[category test, AMS 11]
theorem not_isSubsetSumFree_one_two_three : ¬ IsSubsetSumFree ({1, 2, 3} : Set ℕ) := by
  intro h
  refine (h 3 (by simp)).2 ⟨{1, 2}, ?_, by decide⟩
  intro x hx
  simp at hx
  rcases hx with rfl | rfl <;> simp

namespace Disproof

namespace Erdos876Disproof

/- ## Module 1: Core Definitions -/

section Defs

open Filter Set

/-- Nearest-integer distance `‖x‖ = |x - round x| ∈ [0, 1/2]`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

@[category API, AMS 11]
lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

@[category API, AMS 11]
lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := by
  simpa [distInt] using abs_sub_round x

@[category API, AMS 11]
lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - k| := by
  by_cases h : k = round x
  · subst h; rfl
  · have h1 : (1 : ℝ) ≤ |((round x - k : ℤ) : ℝ)| := by
      have : 1 ≤ |round x - k| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm h))
      exact_mod_cast this
    have htri : |((round x - k : ℤ) : ℝ)| ≤ |x - (round x : ℝ)| + |x - k| := by
      push_cast
      have heq : (round x : ℝ) - k = (x - k) - (x - round x) := by ring
      rw [heq]
      linarith [abs_sub (x - k) (x - round x)]
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    dsimp [distInt]
    linarith

@[category API, AMS 11]
lemma distInt_zero : distInt 0 = 0 := by
  simp [distInt]

@[category API, AMS 11]
lemma distInt_int (k : ℤ) : distInt (k : ℝ) = 0 := by
  have h : distInt (k : ℝ) ≤ |(k : ℝ) - k| := distInt_le_abs_sub_int (k : ℝ) k
  simp only [sub_self, abs_zero] at h
  linarith [distInt_nonneg (k : ℝ)]

@[category API, AMS 11]
lemma distInt_nat (n : ℕ) : distInt (n : ℝ) = 0 := by
  simpa using distInt_int (n : ℤ)

@[category API, AMS 11]
lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (-x) (-round x)
    push_cast at h
    have heq : |-x - -(round x : ℝ)| = |x - (round x : ℝ)| := by
      rw [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg]
    rwa [heq] at h
  · have h := distInt_le_abs_sub_int x (-round (-x))
    push_cast at h
    have heq : |x - -(round (-x) : ℝ)| = |-x - (round (-x) : ℝ)| := by
      rw [show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring, abs_neg]
    rwa [heq] at h

@[category API, AMS 11]
lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + k) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (x + k) (round x + k)
    push_cast at h
    rw [add_sub_add_right_eq_sub] at h
    exact h
  · have h := distInt_le_abs_sub_int x (round (x + k) - k)
    push_cast at h
    have heq : x - ((round (x + k) : ℝ) - k) = (x + k) - (round (x + k) : ℝ) := by ring
    rwa [heq] at h

@[category API, AMS 11]
lemma distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  have h := distInt_le_abs_sub_int (x + y) (round x + round y)
  push_cast at h
  calc distInt (x + y)
      ≤ |(x + y) - ((round x : ℝ) + round y)| := h
    _ = |(x - round x) + (y - round y)| := by ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_add_le _ _

@[category API, AMS 11]
lemma distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  rw [sub_eq_add_neg, ← distInt_neg y]
  exact distInt_add_le x (-y)

@[category API, AMS 11]
lemma distInt_eq_zero_iff (x : ℝ) : distInt x = 0 ↔ ∃ k : ℤ, x = k := by
  constructor
  · intro h
    refine ⟨round x, ?_⟩
    have : x - (round x : ℝ) = 0 := abs_eq_zero.mp h
    linarith
  · rintro ⟨k, rfl⟩
    exact distInt_int k

@[category API, AMS 11]
lemma distInt_nsmul_le (n : ℕ) (x : ℝ) : distInt (n * x) ≤ n * distInt x := by
  induction n with
  | zero => simp [distInt_zero]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    calc distInt (k * x + x)
        ≤ distInt (k * x) + distInt x := distInt_add_le _ _
      _ ≤ k * distInt x + distInt x := by linarith

@[category API, AMS 11]
lemma distInt_eq_abs_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : distInt x = |x| := by
  apply le_antisymm
  · simpa using distInt_le_abs_sub_int x 0
  · by_cases h0 : round x = 0
    · simp [distInt, h0]
    · have habs : (1 : ℝ) ≤ |(round x : ℝ)| := by
        have h1 : 1 ≤ |round x| := Int.one_le_abs h0
        exact_mod_cast h1
      have htri : |(round x : ℝ)| - |x| ≤ |x - (round x : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (round x : ℝ) x
        rw [abs_sub_comm] at this
        linarith
      dsimp [distInt]
      linarith

/-- `H1 S`: reals `θ` with `∑_{s ∈ S} ‖s θ‖ < ∞`. -/
def H1 (S : Set ℕ) : Set ℝ :=
  {θ : ℝ | Summable (fun s : S => distInt ((s : ℕ) * θ))}

/-- `H2 S`: reals `θ` with `∑_{s ∈ S} ‖s θ‖^2 < ∞`. -/
def H2 (S : Set ℕ) : Set ℝ :=
  {θ : ℝ | Summable (fun s : S => (distInt ((s : ℕ) * θ)) ^ 2)}

@[category API, AMS 11]
lemma H1_subset_H2 (S : Set ℕ) : H1 S ⊆ H2 S := by
  intro θ hθ
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun s => ?_) hθ
  have h1 : distInt ((s : ℕ) * θ) ≤ 1 := by linarith [distInt_le_half ((s : ℕ) * θ)]
  nlinarith [distInt_nonneg ((s : ℕ) * θ)]

@[category API, AMS 11]
lemma H1_anti {S T : Set ℕ} (hST : S ⊆ T) : H1 T ⊆ H1 S := by
  intro θ hθ
  change Summable (fun t : T => distInt ((t : ℕ) * θ)) at hθ
  change Summable ((fun t : T => distInt ((t : ℕ) * θ)) ∘ Set.inclusion hST)
  exact hθ.comp_injective (Set.inclusion_injective hST)

@[category API, AMS 11]
lemma H2_anti {S T : Set ℕ} (hST : S ⊆ T) : H2 T ⊆ H2 S := by
  intro θ hθ
  change Summable (fun t : T => (distInt ((t : ℕ) * θ)) ^ 2) at hθ
  change Summable ((fun t : T => (distInt ((t : ℕ) * θ)) ^ 2) ∘ Set.inclusion hST)
  exact hθ.comp_injective (Set.inclusion_injective hST)

@[category API, AMS 11]
lemma H1_iff_enum {S : Set ℕ} (hS : S.Infinite) (θ : ℝ) :
    θ ∈ H1 S ↔ Summable (fun n : ℕ => distInt ((Nat.nth (· ∈ S) n : ℕ) * θ)) := by
  classical
  let e : ℕ ≃ S := Equiv.ofBijective (fun n => ⟨Nat.nth (· ∈ S) n, Nat.nth_mem_of_infinite hS n⟩)
    ⟨fun a b h => Nat.nth_injective hS (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => ⟨Nat.count (· ∈ S) x, Subtype.ext (Nat.nth_count hx)⟩⟩
  exact (Equiv.summable_iff e).symm

@[category API, AMS 11]
lemma H2_iff_enum {S : Set ℕ} (hS : S.Infinite) (θ : ℝ) :
    θ ∈ H2 S ↔ Summable (fun n : ℕ => (distInt ((Nat.nth (· ∈ S) n : ℕ) * θ)) ^ 2) := by
  classical
  let e : ℕ ≃ S := Equiv.ofBijective (fun n => ⟨Nat.nth (· ∈ S) n, Nat.nth_mem_of_infinite hS n⟩)
    ⟨fun a b h => Nat.nth_injective hS (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => ⟨Nat.count (· ∈ S) x, Subtype.ext (Nat.nth_count hx)⟩⟩
  exact (Equiv.summable_iff e).symm

/-- `X ⊆ ℕ` is syndetic with gap bound `K` if every `m ∈ ℕ` has some `d ≤ K` with `m + d ∈ X`. -/
def IsSyndeticWith (X : Set ℕ) (K : ℕ) : Prop :=
  ∀ m : ℕ, ∃ d ≤ K, m + d ∈ X

/-- `X ⊆ ℕ` is thick if it contains arbitrarily long intervals `[z, z + L]`. -/
def IsThick (X : Set ℕ) : Prop :=
  ∀ L : ℕ, ∃ z : ℕ, ∀ j ≤ L, z + j ∈ X

/-- Sum of two disjoint sets' subset sums lies in the union's subset sums. -/
@[category API, AMS 11]
lemma add_mem_subsetSums_union {A B : Set ℕ} (hdisj : Disjoint A B)
    {x y : ℕ} (hx : x ∈ subsetSums A) (hy : y ∈ subsetSums B) :
    x + y ∈ subsetSums (A ∪ B) := by
  rcases hx with ⟨F, hFA, rfl⟩
  rcases hy with ⟨G, hGB, rfl⟩
  have hFG : Disjoint F G := by
    rw [Finset.disjoint_left]
    intro a haF haG
    exact Set.disjoint_left.mp hdisj (hFA haF) (hGB haG)
  refine ⟨F ∪ G, ?_, (Finset.sum_union hFG).symm⟩
  intro a ha
  rcases Finset.mem_union.mp ha with h | h
  · exact Or.inl (hFA h)
  · exact Or.inr (hGB h)

/-- Thick + syndetic covers all sufficiently large naturals. -/
@[category API, AMS 11]
lemma thick_add_syndetic_cofinite {X Y : Set ℕ} {K : ℕ}
    (hX : IsThick X) (hY : IsSyndeticWith Y K) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ x ∈ X, ∃ y ∈ Y, x + y = m := by
  obtain ⟨z, hz⟩ := hX K
  refine ⟨z + K, fun m hm => ?_⟩
  obtain ⟨d, hd, hy⟩ := hY (m - z - K)
  refine ⟨z + (K - d), hz (K - d) (Nat.sub_le K d), m - z - K + d, hy, ?_⟩
  omega

end Defs

/- ## Module 2: Modular Subset-Sum Cover and Divisibility Reduction -/

section Divisibility

open Filter Set

/- ### Part 1: Elementary Stabilizer Proof of Modular Subset-Sum Cover -/

/-- Subset sums of a finite set `U ⊆ ℕ` reduced modulo `N`. -/
def fsMod {N : ℕ} (U : Finset ℕ) : Finset (ZMod N) :=
  U.powerset.image (fun F => ((∑ x ∈ F, x : ℕ) : ZMod N))

@[category API, AMS 11]
lemma zero_mem_fsMod {N : ℕ} (U : Finset ℕ) : (0 : ZMod N) ∈ fsMod U := by
  refine Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset U, ?_⟩
  simp

@[category API, AMS 11]
lemma fsMod_mono {N : ℕ} {U V : Finset ℕ} (h : U ⊆ V) : fsMod (N := N) U ⊆ fsMod V := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨F, hF, rfl⟩
  exact Finset.mem_image.mpr ⟨F, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hF).trans h), rfl⟩

@[category API, AMS 11]
lemma fsMod_insert {N : ℕ} {a : ℕ} {U : Finset ℕ} (ha : a ∉ U) :
    fsMod (N := N) (insert a U) = fsMod U ∪ (fsMod U).image ((a : ZMod N) + ·) := by
  ext y
  simp only [fsMod, Finset.mem_union, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨F, hF, rfl⟩
    by_cases haF : a ∈ F
    · right
      refine ⟨((∑ x ∈ F.erase a, x : ℕ) : ZMod N), ⟨F.erase a, ?_, rfl⟩, ?_⟩
      · intro x hx
        have hxF := Finset.mem_of_mem_erase hx
        have hne := Finset.ne_of_mem_erase hx
        rcases Finset.mem_insert.mp (hF hxF) with rfl | h
        · exact (hne rfl).elim
        · exact h
      · have hsum : a + ∑ x ∈ F.erase a, x = ∑ x ∈ F, x := Finset.add_sum_erase F id haF
        rw [← hsum]
        push_cast
        rfl
    · left
      refine ⟨F, ?_, rfl⟩
      intro x hx
      rcases Finset.mem_insert.mp (hF hx) with rfl | h
      · exact (haF hx).elim
      · exact h
  · rintro (⟨F, hF, rfl⟩ | ⟨_, ⟨F, hF, rfl⟩, rfl⟩)
    · exact ⟨F, hF.trans (Finset.subset_insert a U), rfl⟩
    · have haF : a ∉ F := fun h => ha (hF h)
      refine ⟨insert a F, Finset.insert_subset_insert a hF, ?_⟩
      rw [Finset.sum_insert haF]
      push_cast
      rfl

@[category API, AMS 11]
lemma stab_image_insert {N : ℕ} {A : Finset (ZMod N)} {g c : ZMod N}
    (hg : A.image (g + ·) = A) :
    (A ∪ A.image (c + ·)).image (g + ·) = A ∪ A.image (c + ·) := by
  rw [Finset.image_union, hg, Finset.image_image]
  have hcomm : ((fun x => g + x) ∘ fun x => c + x) = ((fun x => c + x) ∘ fun x => g + x) := by
    funext x; simp [add_left_comm]
  rw [hcomm, ← Finset.image_image, hg]

@[category API, AMS 11]
lemma stab_fsMod_mono {N : ℕ} {U S : Finset ℕ} (hUS : U ⊆ S) {g : ZMod N}
    (hg : (fsMod U).image (g + ·) = fsMod U) :
    (fsMod S).image (g + ·) = fsMod S := by
  classical
  have hdiff : U ∪ (S \ U) = S := Finset.union_sdiff_of_subset hUS
  rw [← hdiff]
  generalize S \ U = V
  induction V using Finset.induction_on with
  | empty => simpa using hg
  | insert a V ha ih =>
    by_cases haU : a ∈ U
    · have : U ∪ insert a V = U ∪ V := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]
        exact ⟨by rintro (h | rfl | h); exacts [Or.inl h, Or.inl haU, Or.inr h],
          by rintro (h | h); exacts [Or.inl h, Or.inr (Or.inr h)]⟩
      rw [this]; exact ih
    · have haUV : a ∉ U ∪ V := by simp [haU, ha]
      have : U ∪ insert a V = insert a (U ∪ V) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [this, fsMod_insert haUV]
      exact stab_image_insert ih

@[category API, AMS 11]
lemma card_fsMod_ge_of_trivial_stab {d : ℕ} [NeZero d] {S : Finset ℕ}
    (hstab : ∀ g : ZMod d, (fsMod S).image (g + ·) = fsMod S → g = 0) :
    1 + (S.filter (fun x => ¬ d ∣ x)).card ≤ (fsMod (N := d) S).card := by
  classical
  suffices h : ∀ U : Finset ℕ, U ⊆ S →
      1 + (U.filter (fun x => ¬ d ∣ x)).card ≤ (fsMod (N := d) U).card from h S Subset.rfl
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _
    have h0 : fsMod (N := d) ∅ = {0} := by
      ext y; simp [fsMod]
    simp [h0]
  | insert a U ha ih =>
    intro hsub
    have hUsub : U ⊆ S := (Finset.subset_insert a U).trans hsub
    have ihU := ih hUsub
    by_cases hda : d ∣ a
    · have hfilt : ((insert a U).filter (fun x => ¬ d ∣ x)) = U.filter (fun x => ¬ d ∣ x) := by
        rw [Finset.filter_insert, if_neg (not_not.mpr hda)]
      rw [hfilt]
      exact ihU.trans (Finset.card_le_card (fsMod_mono (Finset.subset_insert a U)))
    · have hfilt : ((insert a U).filter (fun x => ¬ d ∣ x)) =
          insert a (U.filter (fun x => ¬ d ∣ x)) := by
        rw [Finset.filter_insert, if_pos hda]
      have ha_not_filt : a ∉ U.filter (fun x => ¬ d ∣ x) := by simp [ha]
      rw [hfilt, Finset.card_insert_of_notMem ha_not_filt]
      have hne0 : (a : ZMod d) ≠ 0 := by
        intro h0
        exact hda ((ZMod.natCast_eq_zero_iff a d).mp h0)
      have hnot_stab : (fsMod (N := d) U).image ((a : ZMod d) + ·) ≠ fsMod U := by
        intro heq
        exact hne0 (hstab (a : ZMod d) (stab_fsMod_mono hUsub heq))
      have hinj : Function.Injective ((a : ZMod d) + ·) := add_right_injective (a : ZMod d)
      have hcard_eq : ((fsMod (N := d) U).image ((a : ZMod d) + ·)).card = (fsMod (N := d) U).card :=
        Finset.card_image_of_injective _ hinj
      have hnot_sub : ¬ (fsMod (N := d) U).image ((a : ZMod d) + ·) ⊆ fsMod U := by
        intro hss
        exact hnot_stab (Finset.eq_of_subset_of_card_le hss hcard_eq.ge)
      obtain ⟨w, hw_img, hw_not⟩ := Finset.not_subset.mp hnot_sub
      have hsub_ins : insert w (fsMod (N := d) U) ⊆ fsMod (insert a U) := by
        rw [fsMod_insert ha]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact Finset.mem_union_right _ hw_img
        · exact Finset.mem_union_left _ hxU
      have hcard_lt : (fsMod (N := d) U).card + 1 ≤ (fsMod (N := d) (insert a U)).card := by
        calc (fsMod (N := d) U).card + 1
            = (insert w (fsMod (N := d) U)).card := (Finset.card_insert_of_notMem hw_not).symm
          _ ≤ (fsMod (N := d) (insert a U)).card := Finset.card_le_card hsub_ins
      omega

/-- **Modular Subset-Sum Cover Lemma (Lemma 1.1)**:
If `S ⊆ ℕ` is a finite set such that for every divisor `d ≥ 2` of `M ≥ 1`, at least `d - 1`
elements of `S` are not divisible by `d`, then `subsetSums S` covers all residues mod `M`. -/
@[category API, AMS 11]
theorem subsetSums_mod_eq_univ {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ}
    (hcov : ∀ d : ℕ, 2 ≤ d → d ∣ M → d - 1 ≤ (S.filter (fun x => ¬ d ∣ x)).card) :
    ∀ r : ZMod M, ∃ F ⊆ S, ((∑ x ∈ F, x : ℕ) : ZMod M) = r := by
  classical
  have : NeZero M := ⟨by omega⟩
  suffices hT : fsMod (N := M) S = Finset.univ by
    intro r
    have hr : r ∈ fsMod (N := M) S := by rw [hT]; exact Finset.mem_univ r
    rcases Finset.mem_image.mp hr with ⟨F, hF, hEq⟩
    exact ⟨F, Finset.mem_powerset.mp hF, hEq⟩
  by_contra hne
  let T := fsMod (N := M) S
  -- Stabilizer subgroup H of T in ZMod M
  let H : AddSubgroup (ZMod M) :=
    { carrier := {g : ZMod M | T.image (g + ·) = T}
      zero_mem' := by
        change T.image ((0 : ZMod M) + ·) = T
        ext x; simp
      add_mem' := by
        intro a b ha hb
        change T.image ((a + b) + ·) = T
        have hcomp : ((fun x => (a + b) + x)) = ((fun x => a + x) ∘ fun x => b + x) := by
          funext x; simp [add_assoc]
        rw [hcomp, ← Finset.image_image, hb, ha]
      neg_mem' := by
        intro a ha
        change T.image (-a + ·) = T
        have h1 := congrArg (Finset.image (-a + ·)) ha
        rw [Finset.image_image] at h1
        have hid : ((fun x => -a + x) ∘ fun x => a + x) = id := by
          funext x; simp
        rw [hid, Finset.image_id] at h1
        exact h1.symm }
  let d := H.index
  have hd_mul : d * Nat.card H = M := by
    have := H.index_mul_card
    simpa [d, Nat.card_eq_fintype_card, ZMod.card] using this
  have hd_dvd : d ∣ M := ⟨Nat.card H, hd_mul.symm⟩
  have hd_pos : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    rw [this, zero_mul] at hd_mul
    omega
  have : NeZero d := ⟨by omega⟩
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    have hHtop : H = ⊤ := AddSubgroup.index_eq_one.mp hd1
    apply hne
    ext g
    simp only [Finset.mem_univ, iff_true]
    have hg : g ∈ H := by rw [hHtop]; trivial
    have h0T : (0 : ZMod M) ∈ T := zero_mem_fsMod S
    have : g + 0 ∈ T.image (g + ·) := Finset.mem_image.mpr ⟨0, h0T, rfl⟩
    rw [hg, add_zero] at this
    exact this
  -- Reduction mod d homomorphism φ : ZMod M →+ ZMod d
  let φ : ZMod M →+ ZMod d := ZMod.castHom hd_dvd (ZMod d)
  -- Every g ∈ ZMod M satisfies d • g ∈ H
  have hnsmul : ∀ g : ZMod M, d • g ∈ H := by
    intro g
    have hq : d • (QuotientAddGroup.mk g : ZMod M ⧸ H) = 0 := by
      have hcard : Fintype.card (ZMod M ⧸ H) = d := by
        rw [← Nat.card_eq_fintype_card]; rfl
      rw [← hcard]
      exact card_nsmul_eq_zero
    rw [← QuotientAddGroup.mk_nsmul] at hq
    simpa using (QuotientAddGroup.eq (a := 0) (b := d • g)).mp hq.symm
  -- ker φ ≤ H
  have hker_le : φ.ker ≤ H := by
    intro x hx
    have hφ0 : φ x = 0 := hx
    have hval : ((x.val : ℕ) : ZMod d) = 0 := by
      have hxcast : ((x.val : ℕ) : ZMod M) = x := ZMod.natCast_zmod_val x
      rw [← hxcast] at hφ0
      simpa [φ] using hφ0
    have hdvd : d ∣ x.val := (ZMod.natCast_eq_zero_iff x.val d).mp hval
    rcases hdvd with ⟨q, hq⟩
    have hx_eq : x = d • (q : ZMod M) := by
      rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul, nsmul_eq_mul]
    rw [hx_eq]
    exact hnsmul (q : ZMod M)
  -- φ is surjective, so ker φ has index d, hence ker φ = H
  have hφ_surj : Function.Surjective φ := ZMod.castHom_surjective hd_dvd
  have hker_index : φ.ker.index = d := by
    have hmul : φ.ker.index * Nat.card φ.ker = M := by
      have := φ.ker.index_mul_card
      simpa [Nat.card_eq_fintype_card, ZMod.card] using this
    have hcard_ker : Nat.card (ZMod M ⧸ φ.ker) = d := by
      have e := QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
    simpa [AddSubgroup.index] using hcard_ker
  have hker_card : Nat.card φ.ker = Nat.card H := by
    have h1 := φ.ker.index_mul_card
    have h2 := H.index_mul_card
    rw [hker_index] at h1
    change d * Nat.card H = Nat.card (ZMod M) at h2
    exact Nat.eq_of_mul_eq_mul_left hd_pos (h1.trans h2.symm)
  have hker_eq : φ.ker = H := by
    have hsub_fin : (φ.ker : Set (ZMod M)) ⊆ (H : Set (ZMod M)) := hker_le
    have heq_set : (φ.ker : Set (ZMod M)) = (H : Set (ZMod M)) :=
      Set.eq_of_subset_of_card_le hsub_fin (by simpa [Nat.card_eq_fintype_card] using hker_card.ge)
    exact SetLike.coe_injective heq_set
  -- Image of T under φ is fsMod (N := d) S
  have hTbar : T.image φ = fsMod (N := d) S := by
    dsimp [T, fsMod]
    rw [Finset.image_image]
    congr 1
    funext F
    simp [φ]
  -- fsMod (N := d) S ≠ univ
  have hTbar_ne : fsMod (N := d) S ≠ Finset.univ := by
    intro huniv
    apply hne
    ext g
    simp only [Finset.mem_univ, iff_true]
    have hmem : φ g ∈ T.image φ := by rw [hTbar, huniv]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hmem with ⟨t, ht, hφt⟩
    have hdiff_ker : g - t ∈ φ.ker := by
      change φ (g - t) = 0
      rw [map_sub, hφt, sub_self]
    have hdiff_H : g - t ∈ H := hker_eq ▸ hdiff_ker
    have : (g - t) + t ∈ T.image ((g - t) + ·) := Finset.mem_image.mpr ⟨t, ht, rfl⟩
    rw [hdiff_H, sub_add_cancel] at this
    exact this
  -- fsMod (N := d) S has trivial stabilizer
  have hTbar_stab : ∀ g : ZMod d, (fsMod (N := d) S).image (g + ·) = fsMod (N := d) S → g = 0 := by
    intro g hg
    obtain ⟨a, rfl⟩ := hφ_surj g
    have ha_sub : T.image (a + ·) ⊆ T := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have h1 : φ a + φ t ∈ (fsMod (N := d) S).image (φ a + ·) := by
        rw [← hTbar]
        exact Finset.mem_image.mpr ⟨φ t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, rfl⟩
      rw [hg, ← hTbar] at h1
      rcases Finset.mem_image.mp h1 with ⟨t', ht', hφt'⟩
      have hdiff_ker : (a + t) - t' ∈ φ.ker := by
        change φ ((a + t) - t') = 0
        rw [map_sub, map_add, hφt', sub_self]
      have hdiff_H : (a + t) - t' ∈ H := hker_eq ▸ hdiff_ker
      have : ((a + t) - t') + t' ∈ T.image (((a + t) - t') + ·) :=
        Finset.mem_image.mpr ⟨t', ht', rfl⟩
      rw [hdiff_H, sub_add_cancel] at this
      exact this
    have ha_eq : T.image (a + ·) = T :=
      Finset.eq_of_subset_of_card_le ha_sub
        (Finset.card_image_of_injective T (add_right_injective a)).ge
    have ha_H : a ∈ H := ha_eq
    have ha_ker : a ∈ φ.ker := hker_eq.symm ▸ ha_H
    exact ha_ker
  -- Contradiction on cardinality of fsMod (N := d) S
  have hlb := card_fsMod_ge_of_trivial_stab hTbar_stab
  have hub : (fsMod (N := d) S).card < d := by
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hTbar_ne)
    simpa [ZMod.card] using hlt
  have hcov_d := hcov d hd_ge2 hd_dvd
  omega

/- ### Part 2: Finite Divisibility Reduction -/

/-- Exact integer inequality: for `d_0, ..., d_{k-1} ≥ 2`,
`2^(k-1) * ∑ j, d_j ≤ k * 2^k + ∏ j, d_j`. -/
@[category API, AMS 11]
lemma pow_mul_sum_le_prod :
    ∀ (k : ℕ) (ds : Fin k → ℕ), (∀ j, 2 ≤ ds j) →
      2 ^ (k - 1) * ∑ j, ds j ≤ k * 2 ^ k + ∏ j, ds j := by
  intro k
  induction k with
  | zero =>
    intro ds _
    simp
  | succ k ih =>
    intro ds hds
    cases k with
    | zero =>
      change 2 ^ 0 * ∑ j : Fin 1, ds j ≤ 1 * 2 ^ 1 + ∏ j : Fin 1, ds j
      simp
    | succ m =>
      let ds' : Fin (m + 1) → ℕ := fun j => ds j.castSucc
      have hds' : ∀ j, 2 ≤ ds' j := fun j => hds j.castSucc
      have hih := ih ds' hds'
      have hlast : 2 ≤ ds (Fin.last (m + 1)) := hds (Fin.last (m + 1))
      have hsum : ∑ j : Fin (m + 2), ds j = (∑ j : Fin (m + 1), ds' j) + ds (Fin.last (m + 1)) :=
        Fin.sum_univ_castSucc ds
      have hprod : ∏ j : Fin (m + 2), ds j = (∏ j : Fin (m + 1), ds' j) * ds (Fin.last (m + 1)) :=
        Fin.prod_univ_castSucc ds
      have hDge : 2 ^ (m + 1) ≤ ∏ j : Fin (m + 1), ds' j := by
        calc 2 ^ (m + 1)
            = ∏ _j : Fin (m + 1), 2 := by simp
          _ ≤ ∏ j : Fin (m + 1), ds' j := Finset.prod_le_prod' (fun j _ => hds' j)
      set S := ∑ j : Fin (m + 1), ds' j
      set D := ∏ j : Fin (m + 1), ds' j
      set d := ds (Fin.last (m + 1))
      have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have hpow2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      -- (D - 2^(m+1)) * (d - 2) ≥ 0  <=>  2*D + 2^(m+1)*d ≤ D*d + 2^(m+2)
      have hmul : 2 * D + 2 ^ (m + 1) * d ≤ D * d + 2 * 2 ^ (m + 1) := by
        nlinarith
      rw [hsum, hprod]
      simp only [Nat.add_sub_cancel] at hih ⊢
      calc 2 ^ (m + 1) * (S + d)
          = 2 * (2 ^ m * S) + 2 ^ (m + 1) * d := by rw [hpow1]; ring
        _ ≤ 2 * ((m + 1) * 2 ^ (m + 1) + D) + 2 ^ (m + 1) * d := by omega
        _ = (m + 1) * 2 ^ (m + 2) + (2 * D + 2 ^ (m + 1) * d) := by rw [hpow2]; ring
        _ ≤ (m + 1) * 2 ^ (m + 2) + (D * d + 2 * 2 ^ (m + 1)) := by omega
        _ = (m + 2) * 2 ^ (m + 2) + D * d := by rw [hpow2]; ring

/-- Reduction state at step `k` with constant `C0`. -/
def RedState (A : Set ℕ) (C0 k : ℕ) : Prop :=
  ∃ (D : ℕ) (F : Finset ℕ) (ds : Fin k → ℕ),
    (∀ j, 2 ≤ ds j) ∧
    D = ∏ j, ds j ∧
    (F : Set ℕ) ⊆ A ∧
    F.card ≤ C0 * ∑ j, ds j ∧
    ∀ a ∈ A, a ∉ F → D ∣ a

/-- Uniform upper bound on the number of reduction steps `k`. -/
@[category API, AMS 11]
lemma redState_step_bound {A : Set ℕ} (hInf : A.Infinite)
    {N0 C0 : ℕ} (hN0 : 1 ≤ N0) (hGap : ∀ n ≥ N0, gap A n < n)
    {k : ℕ} (hk : RedState A C0 k) :
    k ≤ N0 + 8 * C0 + 20 := by
  rcases hk with ⟨D, F, ds, hds, hD, _, hFcard, hDdiv⟩
  -- Find j ∈ [0, F.card] such that both e(N0 + 2*j) and e(N0 + 2*j + 1) are not in F
  let e := Nat.nth (· ∈ A)
  have he_strict : StrictMono e := Nat.nth_strictMono hInf
  have he_mem : ∀ n, e n ∈ A := Nat.nth_mem_of_infinite hInf
  -- Pigeonhole on F.card + 1 disjoint pairs
  have hex : ∃ j ≤ F.card, e (N0 + 2 * j) ∉ F ∧ e (N0 + 2 * j + 1) ∉ F := by
    by_contra hall
    push Not at hall
    -- Map each j ∈ range (F.card + 1) to an element of F
    let f : ℕ → ℕ := fun j => if e (N0 + 2 * j) ∈ F then e (N0 + 2 * j) else e (N0 + 2 * j + 1)
    have hf_mem : ∀ j ∈ Finset.range (F.card + 1), f j ∈ F := by
      intro j hj
      have hjle : j ≤ F.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp [f]
      split_ifs with h
      · exact h
      · exact hall j hjle h
    have hf_inj : Set.InjOn f (Finset.range (F.card + 1) : Set ℕ) := by
      intro j1 _ j2 _ hEq
      have hidx : ∀ j, f j = e (N0 + 2 * j) ∨ f j = e (N0 + 2 * j + 1) := by
        intro j; dsimp [f]; split_ifs <;> simp
      rcases hidx j1 with h1 | h1 <;> rcases hidx j2 with h2 | h2 <;>
        rw [h1, h2] at hEq <;> have hinj := he_strict.injective hEq <;> omega
    have hcard := Finset.card_le_card_of_injOn f (fun j hj => hf_mem j hj) hf_inj
    simp at hcard
  obtain ⟨j, hjle, hnot1, hnot2⟩ := hex
  have hdiv1 : D ∣ e (N0 + 2 * j) := hDdiv _ (he_mem _) hnot1
  have hdiv2 : D ∣ e (N0 + 2 * j + 1) := hDdiv _ (he_mem _) hnot2
  have hlt_e : e (N0 + 2 * j) < e (N0 + 2 * j + 1) := he_strict (by omega)
  have hdiv_sub : D ∣ (e (N0 + 2 * j + 1) - e (N0 + 2 * j)) := Nat.dvd_sub hdiv2 hdiv1
  have hD_le_gap : D ≤ e (N0 + 2 * j + 1) - e (N0 + 2 * j) :=
    Nat.le_of_dvd (by omega) hdiv_sub
  have hgap_lt : e (N0 + 2 * j + 1) - e (N0 + 2 * j) < N0 + 2 * j + 1 := by
    have := hGap (N0 + 2 * j + 1) (by omega)
    simpa [gap, e] using this
  have hD_lt : D < N0 + 2 * F.card + 1 := by omega
  -- Now bound k using pow_mul_sum_le_prod
  by_contra hk_gt
  push Not at hk_gt
  have hk_ge2 : 2 ≤ k := by omega
  have hpow_sum := pow_mul_sum_le_prod k ds hds
  rw [← hD] at hpow_sum
  have hD_ge_pow : 2 ^ k ≤ D := by
    rw [hD]
    calc 2 ^ k = ∏ _j : Fin k, 2 := by simp
      _ ≤ ∏ j : Fin k, ds j := Finset.prod_le_prod' (fun j _ => hds j)
  -- 2^(k-1) * D < 2^(k-1) * (N0 + 1) + 2 * C0 * (k * 2^k + D)
  have hineq1 : 2 ^ (k - 1) * D < 2 ^ (k - 1) * (N0 + 1) + 2 * C0 * (k * 2 ^ k + D) := by
    have h1 : 2 ^ (k - 1) * D < 2 ^ (k - 1) * (N0 + 2 * F.card + 1) :=
      Nat.mul_lt_mul_of_pos_left hD_lt (by positivity)
    have h2 : 2 ^ (k - 1) * F.card ≤ C0 * (k * 2 ^ k + D) := by
      calc 2 ^ (k - 1) * F.card
          ≤ 2 ^ (k - 1) * (C0 * ∑ j, ds j) := Nat.mul_le_mul_left _ hFcard
        _ = C0 * (2 ^ (k - 1) * ∑ j, ds j) := by ring
        _ ≤ C0 * (k * 2 ^ k + D) := Nat.mul_le_mul_left _ hpow_sum
    calc 2 ^ (k - 1) * D
        < 2 ^ (k - 1) * (N0 + 2 * F.card + 1) := h1
      _ = 2 ^ (k - 1) * (N0 + 1) + 2 * (2 ^ (k - 1) * F.card) := by ring
      _ ≤ 2 ^ (k - 1) * (N0 + 1) + 2 * (C0 * (k * 2 ^ k + D)) := by omega
      _ = 2 ^ (k - 1) * (N0 + 1) + 2 * C0 * (k * 2 ^ k + D) := by ring
  -- Also 2^k = 2 * 2^(k-1), and for k > N0 + 8*C0 + 20 we have 2^(k-1) ≥ 4*C0 + 2*(N0 + 1 + 4*C0*k)
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ, mul_comm]
  -- Simple induction: for all n ≥ 10, 2^n ≥ 10 * n * n? Even simpler: 2^m ≥ m^2 for m ≥ 4!
  have hpow_quad : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ]
      nlinarith
  have hkm1_ge : 4 ≤ k - 1 := by omega
  have hkm1 : N0 + 8 * C0 + 20 ≤ k - 1 := by omega
  have hk_eq : k = (k - 1) + 1 := by omega
  have hquad : (k - 1) * (k - 1) ≤ 2 ^ (k - 1) := hpow_quad (k - 1) hkm1_ge
  have h4C0 : 4 * C0 ≤ 2 ^ (k - 1) := by nlinarith
  have hLHS : 2 ^ (k - 1) * 2 ^ (k - 1) + 2 * C0 * D ≤ 2 ^ (k - 1) * D := by
    have : 2 ^ (k - 1) * (2 ^ (k - 1) + 2 * C0) ≤ 2 ^ (k - 1) * (2 * 2 ^ (k - 1)) := by
      apply Nat.mul_le_mul_left
      omega
    nlinarith
  have hRHS : 2 ^ (k - 1) * (N0 + 1) + 2 * C0 * (k * 2 ^ k) =
      2 ^ (k - 1) * (N0 + 1 + 4 * C0 * k) := by
    rw [h2k]; ring
  have hcmp : 2 ^ (k - 1) * 2 ^ (k - 1) < 2 ^ (k - 1) * (N0 + 1 + 4 * C0 * k) := by
    linarith
  have hcmp2 : 2 ^ (k - 1) < N0 + 1 + 4 * C0 * k :=
    lt_of_mul_lt_mul_left hcmp (Nat.zero_le _)
  nlinarith

/-- Divisibility Reduction (Lemma 1.2):
From any infinite subset-sum-free `A` with eventually `gap A n < n`, we obtain a rescaled set `B`
that is still infinite, subset-sum-free, has eventually `gap B n < n`, and for every `d ≥ 2`,
has at least `C0 * d` elements not divisible by `d`. -/
@[category API, AMS 11]
theorem divisibility_reduction {A : Set ℕ} (hInf : A.Infinite)
    (hSSF : IsSubsetSumFree A)
    (hGapEv : ∀ᶠ n : ℕ in atTop, gap A n < n) (C0 : ℕ) :
    ∃ B : Set ℕ,
      B.Infinite ∧
      IsSubsetSumFree B ∧
      (∀ᶠ n : ℕ in atTop, gap B n < n) ∧
      ∀ d : ℕ, 2 ≤ d → ∃ S : Finset ℕ, (S : Set ℕ) ⊆ B ∧ (∀ x ∈ S, ¬ d ∣ x) ∧ S.card = C0 * d := by
  classical
  rw [Filter.eventually_atTop] at hGapEv
  obtain ⟨N0', hGap'⟩ := hGapEv
  let N0 := max N0' 1
  have hN0 : 1 ≤ N0 := le_max_right _ _
  have hGap : ∀ n ≥ N0, gap A n < n := fun n hn => hGap' n ((le_max_left _ _).trans hn)
  let Kmax := N0 + 8 * C0 + 20
  have h0 : RedState A C0 0 := ⟨1, ∅, Fin.elim0, fun j => j.elim0, by simp, by simp, by simp, by simp⟩
  let k := Nat.findGreatest (RedState A C0) Kmax
  have hk : RedState A C0 k := Nat.findGreatest_spec (Nat.zero_le Kmax) h0
  have hk_max : ∀ m, RedState A C0 m → m ≤ k := by
    intro m hm
    exact Nat.le_findGreatest (redState_step_bound hInf hN0 hGap hm) hm
  rcases hk with ⟨D, F, ds, hds, hD, hFA, hFcard, hDdiv⟩
  have hDpos : 0 < D := by
    rw [hD]
    exact Finset.prod_pos (fun j _ => by have := hds j; omega)
  let B : Set ℕ := {b : ℕ | D * b ∈ A ∧ D * b ∉ F}
  -- Equivalence: a ∈ A \ F ↔ ∃ b ∈ B, a = D * b
  have hAB_iff : ∀ a, (a ∈ A ∧ a ∉ F) ↔ ∃ b ∈ B, a = D * b := by
    intro a
    constructor
    · rintro ⟨haA, haF⟩
      rcases hDdiv a haA haF with ⟨b, rfl⟩
      exact ⟨b, ⟨haA, haF⟩, rfl⟩
    · rintro ⟨b, ⟨hbA, hbF⟩, rfl⟩
      exact ⟨hbA, hbF⟩
  -- B is infinite
  have hBInf : B.Infinite := by
    have hdiff : (A \ (F : Set ℕ)).Infinite := hInf.sdiff F.finite_toSet
    have himg : (fun b => D * b) '' B = A \ (F : Set ℕ) := by
      ext a
      simp only [Set.mem_image, Set.mem_sdiff, Finset.mem_coe]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact hb
      · intro h; rcases (hAB_iff a).mp h with ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
    intro hBfin
    exact hdiff (himg ▸ hBfin.image _)
  -- B is subset-sum-free
  have hBSSF : IsSubsetSumFree B := by
    intro b hb
    have hDbA : D * b ∈ A := hb.1
    have hpos_Db := (hSSF (D * b) hDbA).1
    have hb_pos : 0 < b := by nlinarith
    refine ⟨hb_pos, ?_⟩
    rintro ⟨G, hGB, hsum⟩
    apply (hSSF (D * b) hDbA).2
    refine ⟨G.image (D * ·), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
      have hg' := hGB hg
      exact ⟨hg'.1.1, Nat.mul_lt_mul_of_pos_left hg'.2 hDpos⟩
    · rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hDpos h),
          ← Finset.mul_sum, ← hsum]
  -- Gap condition for B
  have hBGap : ∀ᶠ n : ℕ in atTop, gap B n < n := by
    by_cases hD1 : D = 1
    · -- k = 0, so F = ∅ and B = A
      have hFempty : F = ∅ := by
        have hk0 : k = 0 := by
          by_contra hkpos
          have : 2 ^ k ≤ D := by
            rw [hD]
            calc 2 ^ k = ∏ _j : Fin k, 2 := by simp
              _ ≤ ∏ j : Fin k, ds j := Finset.prod_le_prod' (fun j _ => hds j)
          have : 2 ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hsum0 : ∑ j : Fin k, ds j = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          exact (Nat.not_lt_zero j.1 (hk0 ▸ j.2)).elim
        rw [hsum0, mul_zero, Nat.le_zero, Finset.card_eq_zero] at hFcard
        exact hFcard
      have hBA : B = A := by
        ext x; simp [B, hD1, hFempty]
      rw [hBA]
      exact Filter.eventually_atTop.mpr ⟨N0, hGap⟩
    · -- D ≥ 2
      have hD2 : 2 ≤ D := by omega
      -- Let M_F = F.sup id + 1; for b with D * b > M_F, b ∈ B ↔ D * b ∈ A
      let M_F : ℕ := F.sup id + 1
      have hF_lt : ∀ x ∈ F, x < M_F := fun x hx =>
        Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
      -- Count of elements of B below a threshold vs elements of A
      -- Specifically, for any b ∈ B with D * b ≥ M_F:
      -- Nat.count (· ∈ A) (D * b) = Nat.count (· ∈ B) b + F.card
      have hcount_rel : ∀ b : ℕ, b ∈ B → M_F ≤ D * b →
          Nat.count (· ∈ A) (D * b) = Nat.count (· ∈ B) b + F.card := by
        intro b _ hDb
        rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
        let SA := (Finset.range (D * b)).filter (· ∈ A)
        let SB := (Finset.range b).filter (· ∈ B)
        have hF_sub : F ⊆ SA := by
          intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (hF_lt x hx) hDb), hFA hx⟩
        have himg_eq : SA \ F = SB.image (D * ·) := by
          ext a
          simp only [SA, SB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
            Finset.mem_image]
          constructor
          · rintro ⟨⟨hlt, haA⟩, haF⟩
            rcases (hAB_iff a).mp ⟨haA, haF⟩ with ⟨x, hxB, rfl⟩
            exact ⟨x, ⟨Nat.lt_of_mul_lt_mul_left hlt, hxB⟩, rfl⟩
          · rintro ⟨x, ⟨hlt, hxB⟩, rfl⟩
            exact ⟨⟨Nat.mul_lt_mul_of_pos_left hlt hDpos, hxB.1⟩, hxB.2⟩
        have hcard_img : (SB.image (D * ·)).card = SB.card :=
          Finset.card_image_of_injective SB (fun x y h => Nat.eq_of_mul_eq_mul_left hDpos h)
        have hcard_sdiff : (SA \ F).card = SA.card - F.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hF_sub]
        have hF_le_SA : F.card ≤ SA.card := Finset.card_le_card hF_sub
        change SA.card = SB.card + F.card
        rw [← hcard_img, ← himg_eq, hcard_sdiff]
        omega
      -- Choose m0 so that e_B(m0 - 1) ≥ M_F and m0 > N0 + F.card
      let eB := Nat.nth (· ∈ B)
      let eA := Nat.nth (· ∈ A)
      have heB_ge : ∀ m, m ≤ eB m := fun m => (Nat.nth_strictMono hBInf).id_le m
      have hcb : ∀ n, Nat.count (· ∈ B) (eB n) = n := Nat.count_nth_of_infinite hBInf
      let m0 := M_F + N0 + F.card + 2
      rw [Filter.eventually_atTop]
      refine ⟨m0, fun m hm => ?_⟩
      have hm_ge : M_F + N0 + F.card + 2 ≤ m := hm
      have hm1 : 1 ≤ m := by omega
      have hbm : M_F ≤ D * eB m := by
        have := heB_ge m; nlinarith
      have hbm1 : M_F ≤ D * eB (m - 1) := by
        have := heB_ge (m - 1)
        have : M_F ≤ m - 1 := by omega
        nlinarith
      have hcm : Nat.count (· ∈ A) (D * eB m) = m + F.card := by
        rw [hcount_rel (eB m) (Nat.nth_mem_of_infinite hBInf m) hbm, hcb m]
      have hcm1 : Nat.count (· ∈ A) (D * eB (m - 1)) = (m - 1) + F.card := by
        rw [hcount_rel (eB (m - 1)) (Nat.nth_mem_of_infinite hBInf (m - 1)) hbm1, hcb (m - 1)]
      have heA_m : eA (m + F.card) = D * eB m := by
        rw [← hcm]
        exact Nat.nth_count (Nat.nth_mem_of_infinite hBInf m).1
      have heA_m1 : eA (m + F.card - 1) = D * eB (m - 1) := by
        have : m + F.card - 1 = (m - 1) + F.card := by omega
        rw [this, ← hcm1]
        exact Nat.nth_count (Nat.nth_mem_of_infinite hBInf (m - 1)).1
      have hgapA := hGap (m + F.card) (by omega)
      simp only [gap] at hgapA ⊢
      change eA (m + F.card) - eA (m + F.card - 1) < m + F.card at hgapA
      rw [heA_m, heA_m1, ← Nat.mul_sub] at hgapA
      change eB m - eB (m - 1) < m
      -- D * (eB m - eB (m - 1)) < m + F.card < 2 * m ≤ D * m
      have hlt2m : m + F.card < D * m := by nlinarith
      nlinarith
  -- Non-divisibility lower bound for every d ≥ 2
  have hBnondiv : ∀ d : ℕ, 2 ≤ d →
      ∃ S : Finset ℕ, (S : Set ℕ) ⊆ B ∧ (∀ x ∈ S, ¬ d ∣ x) ∧ S.card = C0 * d := by
    intro d hd
    let Bad : Set ℕ := {b ∈ B | ¬ d ∣ b}
    by_cases hBadInf : Bad.Infinite
    · obtain ⟨S, hSB, hScard⟩ := hBadInf.exists_subset_card_eq (C0 * d)
      exact ⟨S, fun x hx => (hSB hx).1, fun x hx => (hSB hx).2, hScard⟩
    · rw [Set.not_infinite] at hBadInf
      let E := hBadInf.toFinset
      have hE_gt : C0 * d < E.card := by
        by_contra hle
        push Not at hle
        -- Construct RedState A C0 (k + 1), contradicting maximality of k!
        let ds' : Fin (k + 1) → ℕ := Fin.snoc ds d
        have hds' : ∀ j, 2 ≤ ds' j := by
          intro j
          refine Fin.lastCases ?_ ?_ j
          · simpa [ds'] using hd
          · intro i; simpa [ds'] using hds i
        let F' : Finset ℕ := F ∪ E.image (D * ·)
        have hF'A : (F' : Set ℕ) ⊆ A := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxF | hxE
          · exact hFA hxF
          · rcases Finset.mem_image.mp hxE with ⟨b, hb, rfl⟩
            exact ((hBadInf.mem_toFinset).mp hb).1.1
        have hF'card : F'.card ≤ C0 * ∑ j, ds' j := by
          have hsum' : ∑ j, ds' j = (∑ j, ds j) + d := by
            simp [ds', Fin.sum_univ_castSucc]
          have h1 : F'.card ≤ F.card + (E.image (D * ·)).card := Finset.card_union_le _ _
          have h2 : (E.image (D * ·)).card ≤ E.card := Finset.card_image_le
          rw [hsum', mul_add]
          omega
        have hD'prod : D * d = ∏ j, ds' j := by
          rw [hD]
          simp [ds', Fin.prod_univ_castSucc]
        have hD'div : ∀ a ∈ A, a ∉ F' → D * d ∣ a := by
          intro a haA haF'
          have haF : a ∉ F := fun h => haF' (Finset.mem_union_left _ h)
          rcases hDdiv a haA haF with ⟨b, rfl⟩
          have hbB : b ∈ B := ⟨haA, haF⟩
          have hdb : d ∣ b := by
            by_contra hnd
            have hbE : b ∈ E := hBadInf.mem_toFinset.mpr ⟨hbB, hnd⟩
            exact haF' (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hbE, rfl⟩))
          exact mul_dvd_mul_left D hdb
        have hstate : RedState A C0 (k + 1) :=
          ⟨D * d, F', ds', hds', hD'prod, hF'A, hF'card, hD'div⟩
        have := hk_max (k + 1) hstate
        omega
      obtain ⟨S, hSE, hScard⟩ := Finset.exists_subset_card_eq (le_of_lt hE_gt)
      refine ⟨S, fun x hx => (hBadInf.mem_toFinset.mp (hSE hx)).1,
        fun x hx => (hBadInf.mem_toFinset.mp (hSE hx)).2, hScard⟩
  exact ⟨B, hBInf, hBSSF, hBGap, hBnondiv⟩

end Divisibility

/- ## Module 3: Dyadic Growth and L1-Divergence for Irrational Angles -/

section GrowthAndIrrational

open Filter Set

/- ### Module 2: Polynomial Dyadic Growth of `B` -/

/-- Upper bound `e_B n ≤ C + n^2` from eventually `gap B n < n`. -/
@[category API, AMS 11]
lemma nth_le_quad {B : Set ℕ} (hInf : B.Infinite)
    {N1 : ℕ} (hN1 : 1 ≤ N1) (hGap : ∀ n ≥ N1, gap B n < n) :
    ∀ n : ℕ, Nat.nth (· ∈ B) n ≤ (Nat.nth (· ∈ B) N1 + 1) + n * n := by
  let e := Nat.nth (· ∈ B)
  have hmono : StrictMono e := Nat.nth_strictMono hInf
  intro n
  change e n ≤ (e N1 + 1) + n * n
  by_cases hn : n ≤ N1
  · have : e n ≤ e N1 := hmono.monotone hn
    omega
  · have hge : N1 ≤ n := by omega
    clear hn
    induction n, hge using Nat.le_induction with
    | base => omega
    | succ m hm ih =>
      have hg := hGap (m + 1) (by omega)
      simp only [gap, Nat.add_sub_cancel] at hg
      have hle : e m ≤ e (m + 1) := hmono.monotone (Nat.le_succ m)
      change e (m + 1) - e m < m + 1 at hg
      have : e (m + 1) ≤ e m + m := by omega
      nlinarith

/-- Disjoint translates bound for subset-sum-free sets:
`(k + 1) * |B ∩ (e(k - 1), N]| ≤ N + ∑_{i < k} e i`. -/
@[category API, AMS 11]
lemma card_Ioc_mul_le_of_isSubsetSumFree {B : Set ℕ} [DecidablePred (· ∈ B)] (hInf : B.Infinite)
    (hSSF : IsSubsetSumFree B) (k N : ℕ) (hk : 1 ≤ k) :
    let e := Nat.nth (· ∈ B)
    let t := fun j => ∑ i ∈ Finset.range j, e i
    let B' := (Finset.Ioc (e (k - 1)) N).filter (· ∈ B)
    (k + 1) * B'.card ≤ N + t k := by
  intro e t B'
  have hmono : StrictMono e := Nat.nth_strictMono hInf
  have hmem : ∀ i, e i ∈ B := Nat.nth_mem_of_infinite hInf
  have hpos : ∀ b ∈ B, 0 < b := fun b hb => (hSSF b hb).1
  let P := Finset.range (k + 1) ×ˢ B'
  let f : ℕ × ℕ → ℕ := fun p => p.2 + t p.1
  have hf_mem : ∀ p ∈ P, f p ∈ Finset.Icc 1 (N + t k) := by
    rintro ⟨j, x⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hj, hx⟩
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases Finset.mem_filter.mp (show x ∈ B' from hx) with ⟨hxIoc, hxB⟩
    rcases Finset.mem_Ioc.mp hxIoc with ⟨_, hxN⟩
    have htle : t j ≤ t k := Finset.sum_le_sum_of_subset (Finset.range_mono hjle)
    have hxpos : 1 ≤ x := hpos x hxB
    dsimp only [f]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hf_inj : Set.InjOn f (P : Set (ℕ × ℕ)) := by
    rintro ⟨i, x⟩ hp1 ⟨j, y⟩ hp2 hEq
    rcases Finset.mem_product.mp hp1 with ⟨hi, hx⟩
    rcases Finset.mem_product.mp hp2 with ⟨hj, hy⟩
    have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases Finset.mem_filter.mp (show x ∈ B' from hx) with ⟨hxIoc, hxB⟩
    rcases Finset.mem_filter.mp (show y ∈ B' from hy) with ⟨hyIoc, hyB⟩
    rcases Finset.mem_Ioc.mp hxIoc with ⟨hxgt, _⟩
    rcases Finset.mem_Ioc.mp hyIoc with ⟨hygt, _⟩
    dsimp [f] at hEq
    have hcontra : ∀ (a b u v : ℕ), a < b → b ≤ k → u ∈ B → v ∈ B →
        e (k - 1) < v → u + t a = v + t b → False := by
      intro a b u v hab hbk huB hvB hvgt huv
      have hsplit : t b = t a + ∑ l ∈ Finset.Ico a b, e l := by
        dsimp [t]
        rw [← Finset.sum_range_add_sum_Ico e (le_of_lt hab)]
      have hux : u = v + ∑ l ∈ Finset.Ico a b, e l := by omega
      have hsum_pos : 0 < ∑ l ∈ Finset.Ico a b, e l := by
        have ha_mem : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hab⟩
        have hpos_a : 0 < e a := hpos (e a) (hmem a)
        exact lt_of_lt_of_le hpos_a
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha_mem)
      have hv_lt_u : v < u := by omega
      let G : Finset ℕ := insert v ((Finset.Ico a b).image e)
      have hv_not_img : v ∉ (Finset.Ico a b).image e := by
        intro hmem_img
        rcases Finset.mem_image.mp hmem_img with ⟨l, hl, hle_v⟩
        have hlt_k : l ≤ k - 1 := by
          have := (Finset.mem_Ico.mp hl).2; omega
        have := hmono.monotone hlt_k
        omega
      have hG_sub : (G : Set ℕ) ⊆ B ∩ Set.Iio u := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw_img
        · exact ⟨hvB, hv_lt_u⟩
        · rcases Finset.mem_image.mp hw_img with ⟨l, hl, rfl⟩
          have hlt_k : l ≤ k - 1 := by
            have := (Finset.mem_Ico.mp hl).2; omega
          have hel_lt : e l < u := lt_trans (lt_of_le_of_lt (hmono.monotone hlt_k) hvgt) hv_lt_u
          exact ⟨hmem l, hel_lt⟩
      have hG_sum : ∑ w ∈ G, w = u := by
        dsimp [G]
        rw [Finset.sum_insert hv_not_img,
            Finset.sum_image (fun l1 _ l2 _ h => hmono.injective h), ← hux]
      exact (hSSF u huB).2 ⟨G, hG_sub, hG_sum.symm⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hcontra i j x y hij hjle hxB hyB hygt hEq).elim
    · have : x = y := by omega
      subst this; rfl
    · exact (hcontra j i y x hji hile hyB hxB hxgt hEq.symm).elim
  have hcard := Finset.card_le_card_of_injOn f (fun p hp => hf_mem p hp) hf_inj
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc] at hcard
  omega

/-- **Dyadic Growth Lemma (Lemma 2.1)**:
For all sufficiently large `k`, `B ∩ (2^k, 2^(k+1)]` contains a finite subset of size `200 * k`. -/
@[category API, AMS 11]
theorem dyadic_growth {B : Set ℕ} (hInf : B.Infinite)
    (hSSF : IsSubsetSumFree B)
    (hGapEv : ∀ᶠ n : ℕ in atTop, gap B n < n) :
    ∃ k0 : ℕ, 60 ≤ k0 ∧ ∀ k ≥ k0,
      ∃ F : Finset ℕ, (F : Set ℕ) ⊆ B ∩ Set.Ioc (2 ^ k) (2 ^ (k + 1)) ∧ F.card = 200 * k := by
  classical
  rw [Filter.eventually_atTop] at hGapEv
  obtain ⟨N1', hGap'⟩ := hGapEv
  let N1 := max N1' 1
  have hN1 : 1 ≤ N1 := le_max_right _ _
  have hGap : ∀ n ≥ N1, gap B n < n := fun n hn => hGap' n ((le_max_left _ _).trans hn)
  let e := Nat.nth (· ∈ B)
  have hmono : StrictMono e := Nat.nth_strictMono hInf
  have hmem : ∀ i, e i ∈ B := Nat.nth_mem_of_infinite hInf
  have hcnt_nth : ∀ i, Nat.count (· ∈ B) (e i) = i := Nat.count_nth_of_infinite (p := (· ∈ B)) hInf
  have hpos : ∀ b ∈ B, 0 < b := fun b hb => (hSSF b hb).1
  let C := e N1 + 1
  have he_quad : ∀ n, e n ≤ C + n * n := nth_le_quad hInf hN1 hGap
  -- Partial sum bound: ∑_{i < r} e i ≤ r * C + r ^ 3
  have ht_bound : ∀ r : ℕ, ∑ i ∈ Finset.range r, e i ≤ r * C + r ^ 3 := by
    intro r
    calc ∑ i ∈ Finset.range r, e i
        ≤ ∑ i ∈ Finset.range r, (C + r * r) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hir : i < r := Finset.mem_range.mp hi
          have := he_quad i
          nlinarith
      _ = r * (C + r * r) := by simp
      _ = r * C + r ^ 3 := by ring
  -- Helper: 2 ^ m ≥ 4000 * m for all m ≥ 20 (proved by simple induction)
  have hpow_lin : ∀ m : ℕ, 20 ≤ m → 10000 * m + 1000 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ]
      omega
  -- Choose k0 large enough
  let k0 := max 60 (max (3 * (C + e (N1 + 2) + 30)) 100)
  refine ⟨k0, le_max_left _ _, fun k hk => ?_⟩
  let r := 2 ^ ((k + 1) / 3)
  have hr_pos : 1 ≤ r := Nat.one_le_pow _ _ (by norm_num)
  have hk_div : 20 ≤ (k + 1) / 3 := by omega
  have hr_ge : 10000 * ((k + 1) / 3) + 1000 ≤ r := hpow_lin _ hk_div
  have hr_ge_C : C ≤ r * r := by
    have : C ≤ (k + 1) / 3 := by omega
    nlinarith
  have hr_cube_le : r ^ 3 ≤ 2 ^ (k + 1) := by
    dsimp [r]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2k1_le : 2 ^ (k + 1) ≤ 4 * r ^ 3 := by
    dsimp [r]
    rw [← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- Upper bound M = |(Icc 1 (2^(k+1))).filter (· ∈ B)| ≤ 7 * r^2
  let S_hi := (Finset.Icc 1 (2 ^ (k + 1))).filter (· ∈ B)
  let S_lo := (Finset.Icc 1 (2 ^ k)).filter (· ∈ B)
  let B' := (Finset.Ioc (e (r - 1)) (2 ^ (k + 1))).filter (· ∈ B)
  have hB'_bound : (r + 1) * B'.card ≤ 2 ^ (k + 1) + ∑ i ∈ Finset.range r, e i :=
    card_Ioc_mul_le_of_isSubsetSumFree hInf hSSF r (2 ^ (k + 1)) hr_pos
  have hB'_le : B'.card ≤ 6 * r ^ 2 := by
    have h1 := ht_bound r
    have h2 : r * B'.card ≤ (r + 1) * B'.card := Nat.mul_le_mul_right _ (Nat.le_succ r)
    have h3 : r * C ≤ r ^ 3 := by nlinarith
    have h4 : r * B'.card ≤ 6 * r ^ 3 := by linarith
    have h5 : r * B'.card ≤ r * (6 * r ^ 2) := by linarith
    exact Nat.le_of_mul_le_mul_left h5 hr_pos
  -- Elements of S_hi are either ≤ e (r - 1) (at most r of them) or in B'
  have hS_hi_sub : S_hi ⊆ (Finset.range r).image e ∪ B' := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxIcc, hxB⟩
    rcases Finset.mem_Icc.mp hxIcc with ⟨_, hxle⟩
    by_cases hxr : x ≤ e (r - 1)
    · refine Finset.mem_union.mpr (Or.inl ?_)
      have hcnt : Nat.count (· ∈ B) x < r := by
        have h1 : Nat.count (· ∈ B) x ≤ Nat.count (· ∈ B) (e (r - 1)) :=
          Nat.count_monotone (· ∈ B) hxr
        rw [hcnt_nth (r - 1)] at h1
        omega
      exact Finset.mem_image.mpr ⟨Nat.count (· ∈ B) x, Finset.mem_range.mpr hcnt, Nat.nth_count hxB⟩
    · refine Finset.mem_union.mpr (Or.inr ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hxle⟩, hxB⟩
  have hM_le : S_hi.card ≤ 7 * r ^ 2 := by
    have h1 := Finset.card_le_card hS_hi_sub
    have h2 := Finset.card_union_le ((Finset.range r).image e) B'
    have h3 : ((Finset.range r).image e).card ≤ r := by
      simpa using Finset.card_image_le (f := e) (s := Finset.range r)
    have h4 : r ≤ r ^ 2 := by nlinarith
    omega
  -- Relate S_lo.card and S_hi.card to Nat.count
  have hcount_Icc : ∀ U : ℕ, ((Finset.Icc 1 U).filter (· ∈ B)).card = Nat.count (· ∈ B) (U + 1) := by
    intro U
    rw [Nat.count_eq_card_filter_range]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hxU⟩, hxB⟩; exact ⟨by omega, hxB⟩
    · rintro ⟨hxU, hxB⟩; exact ⟨⟨hpos x hxB, by omega⟩, hxB⟩
  set m := S_lo.card
  set M := S_hi.card
  have hm_eq : m = Nat.count (· ∈ B) (2 ^ k + 1) := hcount_Icc (2 ^ k)
  have hM_eq : M = Nat.count (· ∈ B) (2 ^ (k + 1) + 1) := hcount_Icc (2 ^ (k + 1))
  -- Show m ≥ N1 + 2 (since e (N1 + 2) ≤ 2^k)
  have he_N12_le : e (N1 + 2) ≤ 2 ^ k := by
    have h1 : e (N1 + 2) ≤ (k + 1) / 3 := by omega
    have h2 : (k + 1) / 3 ≤ r := by omega
    have h3 : r ≤ 2 ^ k := by
      dsimp [r]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hm_ge : N1 + 2 ≤ m := by
    rw [hm_eq]
    have h1 : Nat.count (· ∈ B) (e (N1 + 2)) ≤ Nat.count (· ∈ B) (2 ^ k + 1) :=
      Nat.count_monotone (· ∈ B) (by omega)
    rw [hcnt_nth (N1 + 2)] at h1
    exact h1
  -- Show e (m - 1) ≤ 2 ^ k and 2 ^ (k + 1) < e M
  have hem1_le : e (m - 1) ≤ 2 ^ k := by
    by_contra hgt
    push Not at hgt
    have h1 : Nat.count (· ∈ B) (2 ^ k + 1) ≤ Nat.count (· ∈ B) (e (m - 1)) :=
      Nat.count_monotone (· ∈ B) (by omega)
    rw [← hm_eq, hcnt_nth (m - 1)] at h1
    omega
  have heM_gt : 2 ^ (k + 1) < e M := by
    by_contra hle
    push Not at hle
    have h1 : Nat.count (· ∈ B) (e M) < Nat.count (· ∈ B) (2 ^ (k + 1) + 1) :=
      Nat.count_strict_mono (hmem M) (by omega)
    rw [hcnt_nth M, ← hM_eq] at h1
    omega
  have hm_le_M : m ≤ M := Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc_right (Nat.pow_le_pow_right (by norm_num) (by omega))))
  -- Telescope e M - e (m - 1) ≤ (M - m + 1) * M
  have htelescope : ∀ a b : ℕ, N1 ≤ a → a ≤ b →
      e b - e (a - 1) ≤ (b - a + 1) * b := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base =>
      have hg := hGap a ha
      simp only [gap] at hg
      change e a - e (a - 1) < a at hg
      have : (a - a + 1) * a = a := by simp
      omega
    | succ j hj ih =>
      have hg := hGap (j + 1) (by omega)
      simp only [gap, Nat.add_sub_cancel] at hg
      change e (j + 1) - e j < j + 1 at hg
      have hle1 : e (a - 1) ≤ e j := hmono.monotone (by omega)
      have hle2 : e j ≤ e (j + 1) := hmono.monotone (by omega)
      have hstep : e (j + 1) - e (a - 1) = (e j - e (a - 1)) + (e (j + 1) - e j) := by omega
      rw [hstep]
      have hmul_le : (j - a + 1) * j ≤ (j - a + 1) * (j + 1) := Nat.mul_le_mul_left _ (by omega)
      have : j + 1 - a + 1 = (j - a + 1) + 1 := by omega
      rw [this, add_mul, one_mul]
      omega
  have hdiff_gt : 2 ^ k < e M - e (m - 1) := by
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    omega
  have hdiff_le : e M - e (m - 1) ≤ (M - m + 1) * M :=
    htelescope m M (by omega) hm_le_M
  -- Combine: r^3 ≤ 2^(k+1) = 2 * 2^k < 2 * (M - m + 1) * (7 * r^2) = 14 * (M - m + 1) * r^2
  have hkey : r ^ 3 < 14 * (M - m + 1) * r ^ 2 := by
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have h3 : (M - m + 1) * M ≤ (M - m + 1) * (7 * r ^ 2) := Nat.mul_le_mul_left _ hM_le
    nlinarith
  have hr_lt : r < 14 * (M - m + 1) := by
    have hkey' : r * r ^ 2 < (14 * (M - m + 1)) * r ^ 2 := by linarith
    exact lt_of_mul_lt_mul_right hkey' (Nat.zero_le _)
  -- Since r ≥ 10000 * ((k + 1) / 3) + 1000 ≥ 14 * (200 * k + 2):
  have hMm_ge : 200 * k ≤ M - m := by omega
  -- Identify M - m as |((Ioc (2^k) (2^(k+1))).filter (· ∈ B))|
  let S_dyad := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (· ∈ B)
  have hdisj : Disjoint S_lo S_dyad := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx2).1).1
    omega
  have hunion : S_lo ∪ S_dyad = S_hi := by
    ext x
    simp only [S_lo, S_dyad, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hB⟩ | ⟨⟨h1, h2⟩, hB⟩)
      · exact ⟨⟨h1, h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩, hB⟩
      · exact ⟨⟨by omega, h2⟩, hB⟩
    · rintro ⟨⟨h1, h2⟩, hB⟩
      by_cases h : x ≤ 2 ^ k
      · left; exact ⟨⟨h1, h⟩, hB⟩
      · right; exact ⟨⟨by omega, h2⟩, hB⟩
  have hdyad_card : S_dyad.card = M - m := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion] at this
    omega
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq (by omega : 200 * k ≤ S_dyad.card)
  refine ⟨F, ?_, hFcard⟩
  intro x hx
  have hx' := Finset.mem_filter.mp (hFsub hx)
  exact ⟨hx'.2, Finset.mem_Ioc.mp hx'.1⟩

/- ### Module 3: No Irrational `θ` in `H1 B` (Zero Continued Fractions) -/

/-- Dirichlet pigeonhole: for any `θ` and `ε > 0`, `∃ q ≥ 1, distInt (q * θ) < ε`. -/
@[category API, AMS 11]
lemma exists_pos_distInt_lt (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 1 ≤ q ∧ distInt (q * θ) < ε := by
  obtain ⟨M, hMpos, hMlt⟩ : ∃ M : ℕ, 1 ≤ M ∧ (1 : ℝ) / M < ε := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨n + 1, by omega, by push_cast; exact hn⟩
  let f : Fin (M + 1) → Fin M := fun j =>
    ⟨⌊(M : ℝ) * Int.fract ((j : ℕ) * θ)⌋.toNat, by
      have h0 : 0 ≤ Int.fract ((j : ℕ) * θ) := Int.fract_nonneg _
      have h1 : Int.fract ((j : ℕ) * θ) < 1 := Int.fract_lt_one _
      have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
      have hmul_nonneg : 0 ≤ (M : ℝ) * Int.fract ((j : ℕ) * θ) := mul_nonneg hM0.le h0
      have hmul_lt : (M : ℝ) * Int.fract ((j : ℕ) * θ) < (M : ℝ) := by
        calc (M : ℝ) * Int.fract ((j : ℕ) * θ) < (M : ℝ) * 1 := mul_lt_mul_of_pos_left h1 hM0
          _ = M := mul_one _
      have hfl_nonneg : 0 ≤ ⌊(M : ℝ) * Int.fract ((j : ℕ) * θ)⌋ := Int.floor_nonneg.mpr hmul_nonneg
      have hfl_lt : ⌊(M : ℝ) * Int.fract ((j : ℕ) * θ)⌋ < (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hmul_lt)
      omega⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨i, j, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hfloor_eq : ⌊(M : ℝ) * Int.fract ((i : ℕ) * θ)⌋ = ⌊(M : ℝ) * Int.fract ((j : ℕ) * θ)⌋ := by
    have hval := congrArg Fin.val hfeq
    dsimp [f] at hval
    have hi0 : 0 ≤ ⌊(M : ℝ) * Int.fract ((i : ℕ) * θ)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Int.fract_nonneg _))
    have hj0 : 0 ≤ ⌊(M : ℝ) * Int.fract ((j : ℕ) * θ)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Int.fract_nonneg _))
    omega
  have hstep : ∀ a b : ℕ, a < b →
      ⌊(M : ℝ) * Int.fract (a * θ)⌋ = ⌊(M : ℝ) * Int.fract (b * θ)⌋ →
      ∃ q : ℕ, 1 ≤ q ∧ distInt (q * θ) < ε := by
    intro a b hab hfl
    refine ⟨b - a, by omega, ?_⟩
    set k : ℤ := ⌊(M : ℝ) * Int.fract (a * θ)⌋
    have ha1 : (k : ℝ) ≤ (M : ℝ) * Int.fract (a * θ) := Int.floor_le _
    have ha2 : (M : ℝ) * Int.fract (a * θ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hb1 : (k : ℝ) ≤ (M : ℝ) * Int.fract (b * θ) := by rw [hfl]; exact Int.floor_le _
    have hb2 : (M : ℝ) * Int.fract (b * θ) < (k : ℝ) + 1 := by rw [hfl]; exact Int.lt_floor_add_one _
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hdiff_lt : |Int.fract (b * θ) - Int.fract (a * θ)| < 1 / (M : ℝ) := by
      rw [abs_lt]
      constructor
      · rw [← neg_div, div_lt_iff₀ hM0]; linarith
      · rw [lt_div_iff₀ hM0]; linarith
    have hcast : ((b - a : ℕ) : ℝ) * θ - ((⌊(b : ℝ) * θ⌋ - ⌊(a : ℝ) * θ⌋ : ℤ) : ℝ) =
        Int.fract (b * θ) - Int.fract (a * θ) := by
      rw [Nat.cast_sub (le_of_lt hab)]
      simp only [Int.fract, Int.cast_sub]
      ring
    have hdist : distInt (((b - a : ℕ) : ℝ) * θ) ≤ |Int.fract (b * θ) - Int.fract (a * θ)| := by
      rw [← hcast]
      exact distInt_le_abs_sub_int _ (⌊(b : ℝ) * θ⌋ - ⌊(a : ℝ) * θ⌋)
    linarith
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hstep i.val j.val hlt hfloor_eq
  · exact hstep j.val i.val hgt hfloor_eq.symm

/-- For irrational `θ` and `q ≥ 1`, `distInt (q * θ) > 0`. -/
@[category API, AMS 11]
lemma distInt_pos_of_irrational {θ : ℝ} (hIrr : Irrational θ) {q : ℕ} (hq : 1 ≤ q) :
    0 < distInt (q * θ) := by
  have hge := distInt_nonneg (q * θ)
  rcases eq_or_lt_of_le hge with h0 | hpos
  · exfalso
    obtain ⟨k, hk⟩ := (distInt_eq_zero_iff _).mp h0.symm
    apply hIrr
    refine ⟨(k : ℚ) / (q : ℚ), ?_⟩
    push_cast
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    field_simp [hq0]
    linarith
  · exact hpos

/-- Existence of a strictly increasing sequence of best-approximation denominators for irrational `θ`. -/
@[category API, AMS 11]
lemma exists_best_approx_seq {θ : ℝ} (hIrr : Irrational θ) :
    ∃ q : ℕ → ℕ, (∀ k, 1 ≤ q k) ∧ StrictMono q ∧
      (∀ k, distInt ((q (k + 1) : ℝ) * θ) < distInt ((q k : ℝ) * θ)) ∧
      (∀ k d, 1 ≤ d → d < q (k + 1) → distInt ((q k : ℝ) * θ) ≤ distInt ((d : ℝ) * θ)) := by
  classical
  have hnext : ∀ m : ℕ, 1 ≤ m → ∃ q : ℕ, 1 ≤ q ∧ distInt ((q : ℝ) * θ) < distInt ((m : ℝ) * θ) :=
    fun m hm => exists_pos_distInt_lt θ (distInt_pos_of_irrational hIrr hm)
  let step : ℕ → ℕ := fun prev => if h : 1 ≤ prev then Nat.find (hnext prev h) else 1
  let q : ℕ → ℕ := Nat.rec 1 (fun _ prev => step prev)
  have hq_pos : ∀ k, 1 ≤ q k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      change 1 ≤ step (q k)
      dsimp only [step]
      rw [dif_pos ih]
      exact (Nat.find_spec (hnext (q k) ih)).1
  have hq_step : ∀ k, q (k + 1) = Nat.find (hnext (q k) (hq_pos k)) := by
    intro k
    change step (q k) = _
    dsimp only [step]
    rw [dif_pos (hq_pos k)]
  have hq_dist_lt : ∀ k, distInt ((Nat.cast (q (k + 1)) : ℝ) * θ) < distInt ((Nat.cast (q k) : ℝ) * θ) := by
    intro k
    rw [hq_step k]
    exact (Nat.find_spec (hnext (q k) (hq_pos k))).2
  have hq_min : ∀ k d, 1 ≤ d → d < q (k + 1) →
      distInt ((Nat.cast (q k) : ℝ) * θ) ≤ distInt ((d : ℝ) * θ) := by
    intro k d hd hlt
    rw [hq_step k] at hlt
    have hnot := Nat.find_min (hnext (q k) (hq_pos k)) hlt
    push Not at hnot
    exact hnot hd
  have hq_strict : StrictMono q := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    induction k with
    | zero =>
      have hpos1 := hq_pos 1
      have hne : q 1 ≠ 1 := by
        intro h1
        have hlt := hq_dist_lt 0
        change distInt ((Nat.cast (q 1) : ℝ) * θ) < distInt ((Nat.cast 1 : ℝ) * θ) at hlt
        rw [h1] at hlt
        exact lt_irrefl _ hlt
      change 1 < q 1
      omega
    | succ k _ =>
      by_contra hle
      push Not at hle
      have hlt_dist : distInt ((Nat.cast (q (k + 2)) : ℝ) * θ) < distInt ((Nat.cast (q k) : ℝ) * θ) :=
        lt_trans (hq_dist_lt (k + 1)) (hq_dist_lt k)
      rcases eq_or_lt_of_le hle with heq | hlt
      · have := hq_dist_lt (k + 1)
        rw [heq] at this
        exact lt_irrefl _ this
      · have := hq_min k (q (k + 2)) (hq_pos (k + 2)) hlt
        linarith
  exact ⟨q, hq_pos, hq_strict, hq_dist_lt, hq_min⟩

/-- **No Irrational in `H1 B` (Lemma 3.1)**:
For every irrational `θ`, `θ ∉ H1 B`. -/
@[category API, AMS 11]
theorem not_mem_H1_of_irrational {B : Set ℕ} (hInf : B.Infinite)
    (hGapEv : ∀ᶠ n : ℕ in atTop, gap B n < n)
    {θ : ℝ} (hIrr : Irrational θ) : θ ∉ H1 B := by
  classical
  rw [Filter.eventually_atTop] at hGapEv
  obtain ⟨N1', hGap'⟩ := hGapEv
  obtain ⟨N1, hN1_eq⟩ : ∃ x, x = max N1' 1 := ⟨max N1' 1, rfl⟩
  have hN1 : 1 ≤ N1 := hN1_eq ▸ le_max_right _ _
  have hGap : ∀ n ≥ N1, gap B n < n := fun n hn =>
    hGap' n ((le_max_left _ _).trans (hN1_eq ▸ hn))
  obtain ⟨q, hq_pos, hq_strict, hq_dist_lt, hq_min⟩ := exists_best_approx_seq hIrr
  -- Key cross-product lower bound: 1 / (2 * q (k + 1)) < distInt (q k * θ)
  have hq_lb : ∀ k, (1 : ℝ) / (2 * (q (k + 1) : ℝ)) < distInt ((q k : ℝ) * θ) := by
    intro k
    obtain ⟨qk, hqk⟩ : ∃ x : ℕ, x = q k := ⟨q k, rfl⟩
    obtain ⟨qk1, hqk1⟩ : ∃ x : ℕ, x = q (k + 1) := ⟨q (k + 1), rfl⟩
    let pk : ℤ := round ((qk : ℝ) * θ)
    let pk1 : ℤ := round ((qk1 : ℝ) * θ)
    let εk : ℝ := (qk : ℝ) * θ - pk
    let εk1 : ℝ := (qk1 : ℝ) * θ - pk1
    have hεk : |εk| = distInt ((qk : ℝ) * θ) := rfl
    have hεk1 : |εk1| = distInt ((qk1 : ℝ) * θ) := rfl
    have hqlt : (qk : ℝ) < (qk1 : ℝ) := by
      rw [hqk, hqk1]; exact_mod_cast hq_strict (Nat.lt_succ_self k)
    have hεlt : |εk1| < |εk| := by
      rw [hεk, hεk1, hqk, hqk1]; exact hq_dist_lt k
    have hdet_ne : (qk1 : ℤ) * pk - (qk : ℤ) * pk1 ≠ 0 := by
      intro h0
      have hreal : (qk1 : ℝ) * (pk : ℝ) = (qk : ℝ) * (pk1 : ℝ) := by
        have : ((qk1 : ℤ) * pk : ℤ) = (qk : ℤ) * pk1 := sub_eq_zero.mp h0
        exact_mod_cast this
      have hrel : (qk1 : ℝ) * εk = (qk : ℝ) * εk1 := by
        dsimp [εk, εk1]; linarith
      have habs : (qk1 : ℝ) * |εk| = (qk : ℝ) * |εk1| := by
        have h1 := congrArg abs hrel
        rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at h1
        exact h1
      have hεpos : 0 < |εk| := by
        rw [hεk, hqk]; exact distInt_pos_of_irrational hIrr (hq_pos k)
      nlinarith
    have h1 : (1 : ℝ) ≤ |((qk1 : ℤ) * pk - (qk : ℤ) * pk1 : ℝ)| := by
      have : 1 ≤ |(qk1 : ℤ) * pk - (qk : ℤ) * pk1| := Int.one_le_abs hdet_ne
      exact_mod_cast this
    have hid : ((qk1 : ℤ) * pk - (qk : ℤ) * pk1 : ℝ) =
        (qk : ℝ) * εk1 - (qk1 : ℝ) * εk := by
      dsimp [εk, εk1]; push_cast; ring
    rw [hid] at h1
    have htri : |(qk : ℝ) * εk1 - (qk1 : ℝ) * εk| ≤
        (qk : ℝ) * |εk1| + (qk1 : ℝ) * |εk| := by
      calc |(qk : ℝ) * εk1 - (qk1 : ℝ) * εk|
          ≤ |(qk : ℝ) * εk1| + |(qk1 : ℝ) * εk| := abs_sub _ _
        _ = (qk : ℝ) * |εk1| + (qk1 : ℝ) * |εk| := by
            rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    have hq1_pos : (0 : ℝ) < 2 * (qk1 : ℝ) := by
      have : (1 : ℝ) ≤ (qk1 : ℝ) := by rw [hqk1]; exact_mod_cast hq_pos (k + 1)
      linarith
    rw [← hqk, ← hqk1]
    change (1 : ℝ) / (2 * (qk1 : ℝ)) < distInt ((qk : ℝ) * θ)
    rw [div_lt_iff₀ hq1_pos, ← hεk]
    nlinarith [abs_nonneg εk1]
  -- Now assume θ ∈ H1 B and derive a contradiction via doubling blocks
  intro hH1
  rw [H1_iff_enum hInf] at hH1
  let e := Nat.nth (· ∈ B)
  have he_strict : StrictMono e := Nat.nth_strictMono hInf
  let g : ℕ → ℝ := fun n => distInt ((gap B n : ℕ) * θ)
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n => distInt_nonneg _
  have hg_summable : Summable g := by
    have hshift : Summable (fun n : ℕ => distInt ((e (n - 1) : ℕ) * θ)) := by
      have h1 : Summable (fun n : ℕ => distInt ((e n : ℕ) * θ)) := hH1
      -- Compare on n ≥ 1 via shift
      rw [← summable_nat_add_iff 1]
      simpa using h1
    refine Summable.of_nonneg_of_le hg_nonneg (fun n => ?_) (hH1.add hshift)
    dsimp [g, gap]
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, distInt_zero]
      linarith [distInt_nonneg ((e 0 : ℕ) * θ)]
    · have hle : e (n - 1) ≤ e n := he_strict.monotone (Nat.sub_le n 1)
      have hcast : ((e n - e (n - 1) : ℕ) : ℝ) * θ = (e n : ℝ) * θ - (e (n - 1) : ℝ) * θ := by
        rw [Nat.cast_sub hle]; ring
      change distInt (((e n - e (n - 1) : ℕ) : ℝ) * θ) ≤ _
      rw [hcast]
      exact distInt_sub_le _ _
  -- Since g is summable, its tails eventually have sum < 1 / 8
  have htail : ∃ M : ℕ, ∀ a b : ℕ, M ≤ a → a ≤ b →
      ∑ n ∈ Finset.Ioc a b, g n < 1 / 8 := by
    have hca := Metric.cauchySeq_iff.mp hg_summable.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨M, hM⟩ := hca (1 / 8) (by norm_num)
    refine ⟨M, fun a b ha hab => ?_⟩
    have hdist := hM (b + 1) (by omega) (a + 1) (by omega)
    rw [Real.dist_eq] at hdist
    have hsplit : ∑ n ∈ Finset.range (b + 1), g n - ∑ n ∈ Finset.range (a + 1), g n =
        ∑ n ∈ Finset.Ioc a b, g n := by
      have hIco : Finset.Ico (a + 1) (b + 1) = Finset.Ioc a b := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
      rw [← hIco, ← Finset.sum_range_add_sum_Ico g (by omega : a + 1 ≤ b + 1)]
      ring
    rw [hsplit, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => hg_nonneg _))] at hdist
    exact hdist
  obtain ⟨M, hM⟩ := htail
  -- Choose K0 with q K0 ≥ max M N1
  obtain ⟨K0, hqK0_ge_M, hqK0_ge_N1⟩ : ∃ K0 : ℕ, M ≤ q K0 ∧ N1 ≤ q K0 :=
    ⟨max M N1, le_trans (le_max_left M N1) (hq_strict.id_le _),
      le_trans (le_max_right M N1) (hq_strict.id_le _)⟩
  -- Find first K1 > K0 with q K1 ≥ 2 * q K0
  obtain ⟨K1, hK1_gt, hqK1_ge, hK1_min⟩ :
      ∃ K1 : ℕ, K0 < K1 ∧ 2 * q K0 ≤ q K1 ∧ ∀ k < K1, ¬(K0 < k ∧ 2 * q K0 ≤ q k) := by
    have hexK1 : ∃ k, K0 < k ∧ 2 * q K0 ≤ q k := by
      have hle : 2 * q K0 + K0 + 1 ≤ q (2 * q K0 + K0 + 1) := hq_strict.id_le _
      exact ⟨2 * q K0 + K0 + 1, by omega, by omega⟩
    exact ⟨Nat.find hexK1, (Nat.find_spec hexK1).1, (Nat.find_spec hexK1).2,
      fun k hk => Nat.find_min hexK1 hk⟩
  have hqK1_prev_lt : q (K1 - 1) < 2 * q K0 := by
    by_cases h1 : K1 - 1 = K0
    · rw [h1]; have := hq_pos K0; omega
    · have hnot := hK1_min (K1 - 1) (by omega)
      push Not at hnot
      exact hnot (by omega)
  -- On every block (q k, q (k+1)] with k ≥ K0, each term g n > 1 / (2 * q (k+1))
  have hblock_lb : ∀ k, K0 ≤ k →
      ((q (k + 1) - q k : ℕ) : ℝ) / (2 * (q (k + 1) : ℝ)) ≤
        ∑ n ∈ Finset.Ioc (q k) (q (k + 1)), g n := by
    intro k hk
    have hqge : q K0 ≤ q k := hq_strict.monotone hk
    have hqlt : q k < q (k + 1) := hq_strict (Nat.lt_succ_self k)
    have hterm : ∀ n ∈ Finset.Ioc (q k) (q (k + 1)),
        (1 : ℝ) / (2 * (q (k + 1) : ℝ)) ≤ g n := by
      intro n hn
      rcases Finset.mem_Ioc.mp hn with ⟨hnlo, hnhi⟩
      have hgn : 1 ≤ gap B n := by
        change 1 ≤ e n - e (n - 1)
        have : e (n - 1) < e n := he_strict (by omega)
        omega
      have hgn_lt : gap B n < q (k + 1) := by
        have := hGap n (by omega)
        omega
      have h1 := hq_lb k
      have h2 := hq_min k (gap B n) hgn hgn_lt
      linarith
    calc ((q (k + 1) - q k : ℕ) : ℝ) / (2 * (q (k + 1) : ℝ))
        = ∑ _n ∈ Finset.Ioc (q k) (q (k + 1)), ((1 : ℝ) / (2 * (q (k + 1) : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ n ∈ Finset.Ioc (q k) (q (k + 1)), g n := Finset.sum_le_sum hterm
  -- Upper bound from hM on Ioc (q K0) (q K1)
  have hsum_lt : ∑ n ∈ Finset.Ioc (q K0) (q K1), g n < 1 / 8 :=
    hM (q K0) (q K1) hqK0_ge_M (hq_strict.monotone (le_of_lt hK1_gt))
  -- Split into two cases on q K1 vs 2 * q (K1 - 1)
  by_cases hjump : 2 * q (K1 - 1) ≤ q K1
  · -- Last block alone contributes ≥ 1/4
    have hsub : Finset.Ioc (q (K1 - 1)) (q K1) ⊆ Finset.Ioc (q K0) (q K1) :=
      Finset.Ioc_subset_Ioc_left (hq_strict.monotone (by omega))
    have h1 := hblock_lb (K1 - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ K1)] at h1
    have h2 : ∑ n ∈ Finset.Ioc (q (K1 - 1)) (q K1), g n ≤
        ∑ n ∈ Finset.Ioc (q K0) (q K1), g n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hg_nonneg _)
    have hqK1_pos : (0 : ℝ) < 2 * (q K1 : ℝ) := by
      have : (1 : ℝ) ≤ (q K1 : ℝ) := by exact_mod_cast hq_pos K1
      linarith
    have hquarter : (1 : ℝ) / 4 ≤ ((q K1 - q (K1 - 1) : ℕ) : ℝ) / (2 * (q K1 : ℝ)) := by
      rw [le_div_iff₀ hqK1_pos]
      have hcast : ((q K1 - q (K1 - 1) : ℕ) : ℝ) = (q K1 : ℝ) - (q (K1 - 1) : ℝ) :=
        Nat.cast_sub (hq_strict.monotone (by omega))
      rw [hcast]
      have hjumpR : 2 * (q (K1 - 1) : ℝ) ≤ (q K1 : ℝ) := by exact_mod_cast hjump
      linarith
    linarith
  · -- Every block in [K0, K1) has q (k + 1) ≤ q K1 < 4 * q K0
    push Not at hjump
    have hqK1_lt4 : q K1 < 4 * q K0 := by omega
    -- Show ∑_{n ∈ Ioc (q K0) (q K1)} g n ≥ (q K1 - q K0) / (8 * q K0) ≥ 1 / 8
    have htelesc : ∀ j : ℕ, K0 ≤ j → j ≤ K1 →
        ((q j - q K0 : ℕ) : ℝ) / (8 * (q K0 : ℝ)) ≤
          ∑ n ∈ Finset.Ioc (q K0) (q j), g n := by
      intro j hj0 hj1
      induction j, hj0 using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hih := ih (by omega)
        have hblk := hblock_lb m hm
        have hqm1_le : (q (m + 1) : ℝ) ≤ 4 * (q K0 : ℝ) := by
          have : q (m + 1) ≤ q K1 := hq_strict.monotone hj1
          exact_mod_cast (by omega : q (m + 1) ≤ 4 * q K0)
        have hqK0_pos : (0 : ℝ) < (q K0 : ℝ) := by exact_mod_cast hq_pos K0
        have hqm1_pos : (0 : ℝ) < (q (m + 1) : ℝ) := by exact_mod_cast hq_pos (m + 1)
        have hblk2 : ((q (m + 1) - q m : ℕ) : ℝ) / (8 * (q K0 : ℝ)) ≤
            ((q (m + 1) - q m : ℕ) : ℝ) / (2 * (q (m + 1) : ℝ)) := by
          apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
        have hdisj : Disjoint (Finset.Ioc (q K0) (q m)) (Finset.Ioc (q m) (q (m + 1))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have := (Finset.mem_Ioc.mp hx1).2
          have := (Finset.mem_Ioc.mp hx2).1
          omega
        have hunion : Finset.Ioc (q K0) (q m) ∪ Finset.Ioc (q m) (q (m + 1)) =
            Finset.Ioc (q K0) (q (m + 1)) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_Ioc]
          have h1 : q K0 ≤ q m := hq_strict.monotone hm
          have h2 : q m ≤ q (m + 1) := hq_strict.monotone (Nat.le_succ m)
          omega
        rw [← hunion, Finset.sum_union hdisj]
        have hcast : ((q (m + 1) - q K0 : ℕ) : ℝ) =
            ((q m - q K0 : ℕ) : ℝ) + ((q (m + 1) - q m : ℕ) : ℝ) := by
          have h1 : q K0 ≤ q m := hq_strict.monotone hm
          have h2 : q m ≤ q (m + 1) := hq_strict.monotone (Nat.le_succ m)
          exact_mod_cast (by omega : q (m + 1) - q K0 = (q m - q K0) + (q (m + 1) - q m))
        rw [hcast, add_div]
        linarith
    have hfinal := htelesc K1 (le_of_lt hK1_gt) le_rfl
    have hqK0_pos : (0 : ℝ) < 8 * (q K0 : ℝ) := by
      have : (1 : ℝ) ≤ (q K0 : ℝ) := by exact_mod_cast hq_pos K0
      linarith
    have heigth : (1 : ℝ) / 8 ≤ ((q K1 - q K0 : ℕ) : ℝ) / (8 * (q K0 : ℝ)) := by
      rw [le_div_iff₀ hqK0_pos]
      have : (q K0 : ℝ) ≤ ((q K1 - q K0 : ℕ) : ℝ) := by exact_mod_cast (by omega : q K0 ≤ q K1 - q K0)
      linarith
    linarith

end GrowthAndIrrational

/- ## Module 4: Rademacher Binary-Digit Splits -/

section BinarySplit

open Filter Set MeasureTheory

/- ### Rademacher Bit Function and Dyadic Cylinder Bound -/

/-- The `n`-th binary digit (Rademacher bit) of `t ∈ [0, 1)`. -/
noncomputable def rBit (n : ℕ) (t : ℝ) : Bool :=
  decide (⌊(2 : ℝ) ^ (n + 1) * t⌋.toNat % 2 = 1)

/-- The `j`-th dyadic half-open interval of level `N`: `[j / 2^N, (j + 1) / 2^N)`. -/
def dyadicIco (N : ℕ) (j : Fin (2 ^ N)) : Set ℝ :=
  Set.Ico ((j.val : ℝ) / (2 : ℝ) ^ N) (((j.val : ℝ) + 1) / (2 : ℝ) ^ N)

/-- Binary digits of `j < 2^N`, ordered from most significant (`n = 0`) to least (`n = N - 1`). -/
def bitsOf (N : ℕ) (j : Fin (2 ^ N)) : Fin N → Bool :=
  fun n => Nat.testBit j.val (N - 1 - n.val)

@[category API, AMS 11]
lemma testBit_eq_decide_div_mod (m k : ℕ) :
    Nat.testBit m k = decide ((m / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

@[category API, AMS 11]
lemma bitsOf_bijective (N : ℕ) : Function.Bijective (bitsOf N) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro j₁ j₂ hEq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < N
    · let n : Fin N := ⟨N - 1 - k, by omega⟩
      have hsub : N - 1 - n.val = k := by dsimp [n]; omega
      have hfn := congrFun hEq n
      dsimp [bitsOf] at hfn
      rwa [hsub] at hfn
    · have h1 : j₁.val < 2 ^ k := lt_of_lt_of_le j₁.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : j₂.val < 2 ^ k := lt_of_lt_of_le j₂.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  · simp

@[category API, AMS 11]
lemma rBit_eq_bitsOf_of_mem_dyadicIco {N : ℕ} {j : Fin (2 ^ N)} {t : ℝ}
    (ht : t ∈ dyadicIco N j) (n : Fin N) :
    rBit n.val t = bitsOf N j n := by
  rcases ht with ⟨hlo, hhi⟩
  set k : ℕ := N - 1 - n.val
  have hN : N = (n.val + 1) + k := by omega
  have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ (n.val + 1) * (2 : ℝ) ^ k := by
    rw [← pow_add, ← hN]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (n.val + 1) := by positivity
  have hlo' : (j.val : ℝ) / (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (n.val + 1) * t := by
    have h1 := mul_le_mul_of_nonneg_left hlo h2n_pos.le
    rw [h2N] at h1
    have hsimp : (2 : ℝ) ^ (n.val + 1) * ((j.val : ℝ) / ((2 : ℝ) ^ (n.val + 1) * (2 : ℝ) ^ k)) =
        (j.val : ℝ) / (2 : ℝ) ^ k := by
      field_simp
    linarith
  have hhi' : (2 : ℝ) ^ (n.val + 1) * t < ((j.val : ℝ) + 1) / (2 : ℝ) ^ k := by
    have h1 := mul_lt_mul_of_pos_left hhi h2n_pos
    rw [h2N] at h1
    have hsimp : (2 : ℝ) ^ (n.val + 1) * (((j.val : ℝ) + 1) / ((2 : ℝ) ^ (n.val + 1) * (2 : ℝ) ^ k)) =
        ((j.val : ℝ) + 1) / (2 : ℝ) ^ k := by
      field_simp
    linarith
  set q : ℕ := j.val / 2 ^ k
  set rem : ℕ := j.val % 2 ^ k
  have hdiv : 2 ^ k * q + rem = j.val := Nat.div_add_mod j.val (2 ^ k)
  have hrem_lt : rem < 2 ^ k := Nat.mod_lt j.val (by positivity)
  have hq_le : (q : ℝ) ≤ (j.val : ℝ) / (2 : ℝ) ^ k := by
    rw [le_div_iff₀ h2k_pos]
    have : q * 2 ^ k ≤ j.val := by rw [mul_comm]; omega
    exact_mod_cast this
  have hq_hi : ((j.val : ℝ) + 1) / (2 : ℝ) ^ k ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ h2k_pos]
    have : j.val + 1 ≤ (q + 1) * 2 ^ k := by
      have : (q + 1) * 2 ^ k = 2 ^ k * q + 2 ^ k := by ring
      omega
    exact_mod_cast this
  have hfl : ⌊(2 : ℝ) ^ (n.val + 1) * t⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · exact_mod_cast le_trans hq_le hlo'
    · push_cast; exact lt_of_lt_of_le hhi' hq_hi
  dsimp [rBit, bitsOf]
  rw [hfl, Int.toNat_natCast, testBit_eq_decide_div_mod]

/-- Outer-measure bound for any finite-coordinate Rademacher event (no measurability required!). -/
@[category API, AMS 11]
lemma volume_rBit_event_le (N : ℕ) (P : (Fin N → Bool) → Prop) [DecidablePred P] :
    volume {t ∈ Set.Ico (0 : ℝ) 1 | P (fun n : Fin N => rBit n.val t)} ≤
      ENNReal.ofReal (((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ N) := by
  let S : Finset (Fin (2 ^ N)) := Finset.univ.filter (fun j => P (bitsOf N j))
  have hsub : {t ∈ Set.Ico (0 : ℝ) 1 | P (fun n : Fin N => rBit n.val t)} ⊆
      ⋃ j ∈ S, dyadicIco N j := by
    intro t ⟨⟨ht0, ht1⟩, hPt⟩
    have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hmul_nn : 0 ≤ (2 : ℝ) ^ N * t := mul_nonneg h2N_pos.le ht0
    have hmul_lt : (2 : ℝ) ^ N * t < (2 : ℝ) ^ N := by
      calc (2 : ℝ) ^ N * t < (2 : ℝ) ^ N * 1 := mul_lt_mul_of_pos_left ht1 h2N_pos
        _ = (2 : ℝ) ^ N := mul_one _
    have hfl_nn : 0 ≤ ⌊(2 : ℝ) ^ N * t⌋ := Int.floor_nonneg.mpr hmul_nn
    have hfl_lt : ⌊(2 : ℝ) ^ N * t⌋ < ((2 ^ N : ℕ) : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast hmul_lt)
    let j : Fin (2 ^ N) := ⟨⌊(2 : ℝ) ^ N * t⌋.toNat, by omega⟩
    have hj_cast : (j.val : ℝ) = (⌊(2 : ℝ) ^ N * t⌋ : ℝ) := by
      have : (j.val : ℤ) = ⌊(2 : ℝ) ^ N * t⌋ := Int.toNat_of_nonneg hfl_nn
      exact_mod_cast this
    have ht_mem : t ∈ dyadicIco N j := by
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ h2N_pos, hj_cast, mul_comm]
        exact Int.floor_le _
      · rw [lt_div_iff₀ h2N_pos, hj_cast, mul_comm]
        exact Int.lt_floor_add_one _
    have hbits_eq : (fun n : Fin N => rBit n.val t) = bitsOf N j := by
      funext n
      exact rBit_eq_bitsOf_of_mem_dyadicIco ht_mem n
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, ht_mem⟩
    rwa [← hbits_eq]
  have hvol_ico : ∀ j : Fin (2 ^ N), volume (dyadicIco N j) = ENNReal.ofReal (1 / (2 : ℝ) ^ N) := by
    intro j
    dsimp [dyadicIco]
    rw [Real.volume_Ico]
    congr 1
    ring
  have hcard_eq : S.card = (Finset.univ.filter P).card := by
    refine Finset.card_bij (fun j _ => bitsOf N j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ hEq
      exact (bitsOf_bijective N).1 hEq
    · intro x hx
      obtain ⟨j, rfl⟩ := (bitsOf_bijective N).2 x
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  calc volume {t ∈ Set.Ico (0 : ℝ) 1 | P (fun n : Fin N => rBit n.val t)}
      ≤ volume (⋃ j ∈ S, dyadicIco N j) := measure_mono hsub
    _ ≤ ∑ j ∈ S, volume (dyadicIco N j) := measure_biUnion_finset_le S (dyadicIco N)
    _ = ∑ _j ∈ S, ENNReal.ofReal (1 / (2 : ℝ) ^ N) := by
        refine Finset.sum_congr rfl (fun j _ => hvol_ico j)
    _ = (S.card : ENNReal) * ENNReal.ofReal (1 / (2 : ℝ) ^ N) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((S.card : ℝ) * (1 / (2 : ℝ) ^ N)) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal (((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ N) := by
        rw [hcard_eq, mul_one_div]

/- ### Product-Expectation Identity and the Three Core Measure Bounds -/

@[category API, AMS 11]
lemma sum_prod_bool_eq (N : ℕ) (w : Fin N → Bool → ℝ) :
    (∑ x : Fin N → Bool, ∏ i : Fin N, w i (x i)) =
      ∏ i : Fin N, (w i false + w i true) := by
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_bool, add_comm]

/-- Bound A: the probability that `rBit n t = true` for all `n ∈ F` is at most `(1/2)^|F|`. -/
@[category API, AMS 11]
lemma volume_rBit_all_true_le (F : Finset ℕ) :
    volume {t ∈ Set.Ico (0 : ℝ) 1 | ∀ n ∈ F, rBit n t = true} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ F.card) := by
  classical
  let N := F.sup id + 1
  have hFlt : ∀ n ∈ F, n < N := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  let P : (Fin N → Bool) → Prop := fun x => ∀ i : Fin N, i.val ∈ F → x i = true
  have hsub : {t ∈ Set.Ico (0 : ℝ) 1 | ∀ n ∈ F, rBit n t = true} ⊆
      {t ∈ Set.Ico (0 : ℝ) 1 | P (fun n : Fin N => rBit n.val t)} := by
    intro t ⟨ht, hall⟩
    exact ⟨ht, fun i hi => hall i.val hi⟩
  -- Count solutions to P via product-expectation identity
  let w : Fin N → Bool → ℝ := fun i b =>
    if i.val ∈ F then (if b = true then 1 else 0) else 1
  have hsum_w : (∑ x : Fin N → Bool, ∏ i : Fin N, w i (x i)) =
      ((Finset.univ.filter P).card : ℝ) := by
    have hterm : ∀ x : Fin N → Bool,
        (∏ i : Fin N, w i (x i)) = if P x then (1 : ℝ) else 0 := by
      intro x
      by_cases hx : P x
      · rw [if_pos hx]
        refine Finset.prod_eq_one (fun i _ => ?_)
        dsimp [w]
        split_ifs with h1 h2
        · rfl
        · exact (h2 (hx i h1)).elim
        · rfl
      · rw [if_neg hx]
        dsimp [P] at hx
        push Not at hx
        rcases hx with ⟨i, hiF, hxi⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        dsimp [w]
        rw [if_pos hiF, if_neg hxi]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_boole]
  have hprod_w : (∏ i : Fin N, (w i false + w i true)) =
      (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ F.card := by
    let Ffin : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val ∈ F)
    have hFfin_card : Ffin.card = F.card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro n hn; exact ⟨⟨n, hFlt n hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
    have hfac : ∀ i : Fin N, w i false + w i true = (2 : ℝ) * (if i ∈ Ffin then (1 / 2 : ℝ) else 1) := by
      intro i
      dsimp [w, Ffin]
      by_cases hi : i.val ∈ F
      · simp [hi]
      · simp [hi]; norm_num
    rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter, hFfin_card]
  have hcard_div : ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ N = (1 / 2 : ℝ) ^ F.card := by
    rw [← hsum_w, sum_prod_bool_eq, hprod_w, mul_div_cancel_left₀ _ (by positivity)]
  calc volume {t ∈ Set.Ico (0 : ℝ) 1 | ∀ n ∈ F, rBit n t = true}
      ≤ volume {t ∈ Set.Ico (0 : ℝ) 1 | P (fun n : Fin N => rBit n.val t)} := measure_mono hsub
    _ ≤ ENNReal.ofReal (((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ N) := volume_rBit_event_le N P
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ F.card) := by rw [hcard_div]

/-- Bound B (Rational Chernoff): for any `F : Finset ℕ` and target bit `b0`,
`volume {t ∈ [0, 1) | 10 * |{n ∈ F : rBit n t = b0}| ≤ |F|} ≤ (3/4)^|F|`. -/
@[category API, AMS 11]
lemma volume_rBit_chernoff_le (F : Finset ℕ) (b0 : Bool) :
    volume {t ∈ Set.Ico (0 : ℝ) 1 | 10 * (F.filter (fun n => rBit n t = b0)).card ≤ F.card} ≤
      ENNReal.ofReal ((3 / 4 : ℝ) ^ F.card) := by
  classical
  let N := F.sup id + 1
  have hFlt : ∀ n ∈ F, n < N := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  let Ffin : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val ∈ F)
  have hFfin_card : Ffin.card = F.card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro n hn; exact ⟨⟨n, hFlt n hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
  let P : (Fin N → Bool) → Prop := fun x =>
    10 * (Ffin.filter (fun i => x i = b0)).card ≤ F.card
  have hsub : {t ∈ Set.Ico (0 : ℝ) 1 | 10 * (F.filter (fun n => rBit n t = b0)).card ≤ F.card} ⊆
      {t ∈ Set.Ico (0 : ℝ) 1 | P (fun n : Fin N => rBit n.val t)} := by
    intro t ⟨ht, hcard⟩
    refine ⟨ht, ?_⟩
    have hceq : (Ffin.filter (fun i => rBit i.val t = b0)).card =
        (F.filter (fun n => rBit n t = b0)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiF, hbit⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiF).2, hbit⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnF, hbit⟩
        exact ⟨⟨n, hFlt n hnF⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnF⟩, hbit⟩, rfl⟩
    dsimp [P]
    omega
  -- Exponential-moment weight: (1/4) when i ∈ Ffin and x i = b0, else 1
  let w : Fin N → Bool → ℝ := fun i b =>
    if i ∈ Ffin then (if b = b0 then (1 / 4 : ℝ) else 1) else 1
  have hprod_eval : ∀ x : Fin N → Bool,
      (∏ i : Fin N, w i (x i)) = (1 / 4 : ℝ) ^ (Ffin.filter (fun i => x i = b0)).card := by
    intro x
    have hsplit : (∏ i : Fin N, w i (x i)) = ∏ i ∈ Ffin, (if x i = b0 then (1 / 4 : ℝ) else 1) := by
      calc (∏ i : Fin N, w i (x i))
          = (∏ i ∈ Ffin, w i (x i)) * (∏ i ∈ Finset.univ \ Ffin, w i (x i)) := by
            rw [← Finset.prod_union disjoint_sdiff_self_right,
                Finset.union_sdiff_of_subset (Finset.subset_univ Ffin)]
        _ = (∏ i ∈ Ffin, (if x i = b0 then (1 / 4 : ℝ) else 1)) * 1 := by
            congr 1
            · refine Finset.prod_congr rfl (fun i hi => by dsimp [w]; rw [if_pos hi])
            · refine Finset.prod_eq_one (fun i hi => by
                dsimp [w]; rw [if_neg (Finset.mem_sdiff.mp hi).2])
        _ = ∏ i ∈ Ffin, (if x i = b0 then (1 / 4 : ℝ) else 1) := mul_one _
    rw [hsplit, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hprod_ge : ∀ x : Fin N → Bool, P x →
      (5 / 6 : ℝ) ^ F.card ≤ ∏ i : Fin N, w i (x i) := by
    intro x hx
    rw [hprod_eval x]
    set k := (Ffin.filter (fun i => x i = b0)).card
    have h10 : ((5 / 6 : ℝ) ^ F.card) ^ 10 ≤ ((1 / 4 : ℝ) ^ k) ^ 10 := by
      have hbase : (5 / 6 : ℝ) ^ 10 ≤ 1 / 4 := by norm_num
      calc ((5 / 6 : ℝ) ^ F.card) ^ 10
          = ((5 / 6 : ℝ) ^ 10) ^ F.card := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (1 / 4 : ℝ) ^ F.card := pow_le_pow_left₀ (by positivity) hbase F.card
        _ ≤ (1 / 4 : ℝ) ^ (10 * k) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hx
        _ = ((1 / 4 : ℝ) ^ k) ^ 10 := by rw [mul_comm, pow_mul]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 10 ≠ 0)).mp h10
  have hsum_eq : (∑ x : Fin N → Bool, ∏ i : Fin N, w i (x i)) =
      (2 : ℝ) ^ N * (5 / 8 : ℝ) ^ F.card := by
    rw [sum_prod_bool_eq]
    have hfac : ∀ i : Fin N, w i false + w i true = (2 : ℝ) * (if i ∈ Ffin then (5 / 8 : ℝ) else 1) := by
      intro i
      dsimp [w]
      by_cases hi : i ∈ Ffin
      · cases b0 <;> simp [hi] <;> norm_num
      · simp [hi]; norm_num
    rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter, hFfin_card]
  have hmarkov : ((Finset.univ.filter P).card : ℝ) * (5 / 6 : ℝ) ^ F.card ≤
      (2 : ℝ) ^ N * (5 / 8 : ℝ) ^ F.card := by
    calc ((Finset.univ.filter P).card : ℝ) * (5 / 6 : ℝ) ^ F.card
        = ∑ _x ∈ Finset.univ.filter P, (5 / 6 : ℝ) ^ F.card := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Finset.univ.filter P, ∏ i : Fin N, w i (x i) :=
          Finset.sum_le_sum (fun x hx => hprod_ge x (Finset.mem_filter.mp hx).2)
      _ ≤ ∑ x : Fin N → Bool, ∏ i : Fin N, w i (x i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => by
            rw [hprod_eval x]; positivity)
      _ = (2 : ℝ) ^ N * (5 / 8 : ℝ) ^ F.card := hsum_eq
  have hcard_le : ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ N ≤ (3 / 4 : ℝ) ^ F.card := by
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hpos2 : (0 : ℝ) < (5 / 6 : ℝ) ^ F.card := by positivity
    rw [div_le_iff₀ hpos1]
    have h34 : (3 / 4 : ℝ) ^ F.card * (5 / 6 : ℝ) ^ F.card = (5 / 8 : ℝ) ^ F.card := by
      rw [← mul_pow]; norm_num
    have hmul : ((Finset.univ.filter P).card : ℝ) * (5 / 6 : ℝ) ^ F.card ≤
        ((3 / 4 : ℝ) ^ F.card * (2 : ℝ) ^ N) * (5 / 6 : ℝ) ^ F.card := by
      calc ((Finset.univ.filter P).card : ℝ) * (5 / 6 : ℝ) ^ F.card
          ≤ (2 : ℝ) ^ N * (5 / 8 : ℝ) ^ F.card := hmarkov
        _ = (2 : ℝ) ^ N * ((3 / 4 : ℝ) ^ F.card * (5 / 6 : ℝ) ^ F.card) := by rw [h34]
        _ = ((3 / 4 : ℝ) ^ F.card * (2 : ℝ) ^ N) * (5 / 6 : ℝ) ^ F.card := by ring
    exact le_of_mul_le_mul_right hmul hpos2
  calc volume {t ∈ Set.Ico (0 : ℝ) 1 | 10 * (F.filter (fun n => rBit n t = b0)).card ≤ F.card}
      ≤ volume {t ∈ Set.Ico (0 : ℝ) 1 | P (fun n : Fin N => rBit n.val t)} := measure_mono hsub
    _ ≤ ENNReal.ofReal (((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ N) := volume_rBit_event_le N P
    _ ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ F.card) := ENNReal.ofReal_le_ofReal hcard_le

/-- Elementary convexity inequality: for `u ∈ [0, 1/2]`, `(1 + exp (-u)) / 2 ≤ exp (-u / 3)`. -/
@[category API, AMS 11]
lemma half_one_add_exp_neg_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (1 + Real.exp (-u)) / 2 ≤ Real.exp (-u / 3) := by
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    have := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hexp_neg_half : Real.exp (-1 / 2) ≤ 2 / 3 := by
    have h1 : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
    rw [h1]
    have hpos : (0 : ℝ) < 3 / 2 := by norm_num
    calc (Real.exp (1 / 2))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ hpos hexp_half
      _ = 2 / 3 := by norm_num
  have hconv : Real.exp (-u) ≤ (1 - 2 * u) * Real.exp 0 + (2 * u) * Real.exp (-1 / 2) := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 / 2 : ℝ))
      (by linarith : 0 ≤ 1 - 2 * u) (by linarith : 0 ≤ 2 * u) (by ring : (1 - 2 * u) + 2 * u = 1)
    have harg : (1 - 2 * u) • (0 : ℝ) + (2 * u) • (-1 / 2 : ℝ) = -u := by
      simp only [smul_eq_mul]; ring
    rw [harg] at h
    simpa [smul_eq_mul] using h
  rw [Real.exp_zero, mul_one] at hconv
  have hlin : Real.exp (-u) ≤ 1 - (2 / 3) * u := by nlinarith
  have hfinal : 1 - u / 3 ≤ Real.exp (-u / 3) := by
    have := Real.add_one_le_exp (-u / 3)
    linarith
  linarith

/-- Bound C: if `a : ℕ → ℝ` has `0 ≤ a n ≤ 1/2` and `¬ Summable a`, then almost no `t ∈ [0, 1)`
makes the thinned series `∑_{rBit n t = b0} a n` summable. -/
@[category API, AMS 11]
lemma volume_rBit_summable_eq_zero {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1 / 2)
    (hdiv : ¬ Summable a) (b0 : Bool) :
    volume {t ∈ Set.Ico (0 : ℝ) 1 | Summable (fun n : ℕ => if rBit n t = b0 then a n else 0)} = 0 := by
  classical
  let E : ℕ → Set ℝ := fun L =>
    {t ∈ Set.Ico (0 : ℝ) 1 |
      ∀ N : ℕ, (∑ n ∈ Finset.range N, (if rBit n t = b0 then a n else 0)) ≤ (L : ℝ)}
  have hsub : {t ∈ Set.Ico (0 : ℝ) 1 |
      Summable (fun n : ℕ => if rBit n t = b0 then a n else 0)} ⊆ ⋃ L : ℕ, E L := by
    intro t ⟨ht, hsum⟩
    refine Set.mem_iUnion.mpr ⟨⌈∑' n : ℕ, (if rBit n t = b0 then a n else 0)⌉₊, ht, fun N => ?_⟩
    have hnn : ∀ n, 0 ≤ (if rBit n t = b0 then a n else 0) := fun n => by
      split_ifs
      · exact ha0 n
      · exact le_rfl
    have hle := hsum.sum_le_tsum (Finset.range N) (fun n _ => hnn n)
    exact le_trans hle (Nat.le_ceil _)
  have hEL_zero : ∀ L : ℕ, volume (E L) = 0 := by
    intro L
    -- For every N, volume (E L) ≤ ofReal (exp L * exp (-(∑_{n < N} a n) / 3))
    have hbound : ∀ N : ℕ, volume (E L) ≤
        ENNReal.ofReal (Real.exp (L : ℝ) * Real.exp (-(∑ n ∈ Finset.range N, a n) / 3)) := by
      intro N
      let P : (Fin N → Bool) → Prop := fun x =>
        (∑ i : Fin N, (if x i = b0 then a i.val else 0)) ≤ (L : ℝ)
      have hsubN : E L ⊆ {t ∈ Set.Ico (0 : ℝ) 1 | P (fun n : Fin N => rBit n.val t)} := by
        intro t ⟨ht, hbd⟩
        refine ⟨ht, ?_⟩
        dsimp [P]
        rw [Fin.sum_univ_eq_sum_range (fun n => if rBit n t = b0 then a n else 0) N]
        exact hbd N
      let w : Fin N → Bool → ℝ := fun i b =>
        Real.exp (-(if b = b0 then a i.val else 0))
      have hprod_ge : ∀ x : Fin N → Bool, P x →
          Real.exp (-(L : ℝ)) ≤ ∏ i : Fin N, w i (x i) := by
        intro x hx
        dsimp [w]
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
        exact Real.exp_le_exp.mpr (neg_le_neg hx)
      have hsum_le : (∑ x : Fin N → Bool, ∏ i : Fin N, w i (x i)) ≤
          (2 : ℝ) ^ N * Real.exp (-(∑ n ∈ Finset.range N, a n) / 3) := by
        rw [sum_prod_bool_eq]
        have hfac : ∀ i : Fin N,
            w i false + w i true ≤ (2 : ℝ) * Real.exp (-a i.val / 3) := by
          intro i
          have h1 := half_one_add_exp_neg_le (ha0 i.val) (ha1 i.val)
          dsimp [w]
          cases b0 <;> simp <;> linarith
        calc (∏ i : Fin N, (w i false + w i true))
            ≤ ∏ i : Fin N, ((2 : ℝ) * Real.exp (-a i.val / 3)) :=
              Finset.prod_le_prod (fun i _ => by dsimp [w]; positivity) (fun i _ => hfac i)
          _ = (2 : ℝ) ^ N * ∏ i : Fin N, Real.exp (-a i.val / 3) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = (2 : ℝ) ^ N * Real.exp (∑ i : Fin N, (-a i.val / 3)) := by
              rw [← Real.exp_sum]
          _ = (2 : ℝ) ^ N * Real.exp (-(∑ n ∈ Finset.range N, a n) / 3) := by
              congr 2
              rw [← Finset.sum_div, Finset.sum_neg_distrib, Fin.sum_univ_eq_sum_range a N]
      have hcard_le : ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ N ≤
          Real.exp (L : ℝ) * Real.exp (-(∑ n ∈ Finset.range N, a n) / 3) := by
        have hmark : ((Finset.univ.filter P).card : ℝ) * Real.exp (-(L : ℝ)) ≤
            (2 : ℝ) ^ N * Real.exp (-(∑ n ∈ Finset.range N, a n) / 3) := by
          calc ((Finset.univ.filter P).card : ℝ) * Real.exp (-(L : ℝ))
              = ∑ _x ∈ Finset.univ.filter P, Real.exp (-(L : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ Finset.univ.filter P, ∏ i : Fin N, w i (x i) :=
                Finset.sum_le_sum (fun x hx => hprod_ge x (Finset.mem_filter.mp hx).2)
            _ ≤ ∑ x : Fin N → Bool, ∏ i : Fin N, w i (x i) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun x _ _ => Finset.prod_nonneg (fun i _ => by dsimp [w]; positivity))
            _ ≤ (2 : ℝ) ^ N * Real.exp (-(∑ n ∈ Finset.range N, a n) / 3) := hsum_le
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
        have hexp_pos : 0 < Real.exp (-(L : ℝ)) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_left hmark (Real.exp_pos (L : ℝ)).le
        have hcancel : Real.exp (L : ℝ) * (((Finset.univ.filter P).card : ℝ) * Real.exp (-(L : ℝ))) =
            ((Finset.univ.filter P).card : ℝ) := by
          rw [← mul_assoc, mul_comm (Real.exp (L : ℝ)), mul_assoc, ← Real.exp_add,
              add_neg_cancel, Real.exp_zero, mul_one]
        linarith
      calc volume (E L)
          ≤ volume {t ∈ Set.Ico (0 : ℝ) 1 | P (fun n : Fin N => rBit n.val t)} := measure_mono hsubN
        _ ≤ ENNReal.ofReal (((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ N) := volume_rBit_event_le N P
        _ ≤ ENNReal.ofReal (Real.exp (L : ℝ) * Real.exp (-(∑ n ∈ Finset.range N, a n) / 3)) :=
            ENNReal.ofReal_le_ofReal hcard_le
    -- Since a is nonneg and not summable, partial sums are unbounded above
    have hunb : ∀ B : ℝ, ∃ N : ℕ, B < ∑ n ∈ Finset.range N, a n := by
      intro B
      by_contra hall
      push Not at hall
      exact hdiv (summable_of_sum_range_le ha0 hall)
    -- Show volume (E L) ≤ ε for every ε > 0
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    rw [zero_add]
    have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    obtain ⟨N, hN⟩ := hunb (3 * ((L : ℝ) + |Real.log (ε : ℝ)| + 1))
    have hexp_le : Real.exp (L : ℝ) * Real.exp (-(∑ n ∈ Finset.range N, a n) / 3) ≤ (ε : ℝ) := by
      rw [← Real.exp_add]
      have harg : (L : ℝ) + -(∑ n ∈ Finset.range N, a n) / 3 ≤ Real.log (ε : ℝ) := by
        have := neg_abs_le (Real.log (ε : ℝ))
        linarith
      calc Real.exp ((L : ℝ) + -(∑ n ∈ Finset.range N, a n) / 3)
          ≤ Real.exp (Real.log (ε : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (ε : ℝ) := Real.exp_log hεR
    calc volume (E L)
        ≤ ENNReal.ofReal (Real.exp (L : ℝ) * Real.exp (-(∑ n ∈ Finset.range N, a n) / 3)) := hbound N
      _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hexp_le
      _ = (ε : ENNReal) := ENNReal.ofReal_coe_nnreal
  refine nonpos_iff_eq_zero.mp ?_
  calc volume {t ∈ Set.Ico (0 : ℝ) 1 | Summable (fun n : ℕ => if rBit n t = b0 then a n else 0)}
      ≤ volume (⋃ L : ℕ, E L) := measure_mono hsub
    _ ≤ ∑' L : ℕ, volume (E L) := measure_iUnion_le E
    _ = 0 := by simp [hEL_zero]

/- ### Geometric Tail Bound and Set-Splitting Helpers -/

@[category API, AMS 11]
lemma tsum_three_fourths_shift_lt :
    (∑' k : ℕ, ENNReal.ofReal ((3 / 4 : ℝ) ^ (k + 20))) < ENNReal.ofReal (1 / 10) := by
  have hsum : HasSum (fun k : ℕ => (3 / 4 : ℝ) ^ (k + 20)) ((3 / 4 : ℝ) ^ 20 * 4) := by
    have hgeom : HasSum (fun k : ℕ => (3 / 4 : ℝ) ^ k) (1 - (3 / 4 : ℝ))⁻¹ :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hmul := hgeom.mul_left ((3 / 4 : ℝ) ^ 20)
    have hval : (3 / 4 : ℝ) ^ 20 * (1 - (3 / 4 : ℝ))⁻¹ = (3 / 4 : ℝ) ^ 20 * 4 := by norm_num
    rw [hval] at hmul
    have hfun : (fun k : ℕ => (3 / 4 : ℝ) ^ (k + 20)) =
        (fun k : ℕ => (3 / 4 : ℝ) ^ 20 * (3 / 4 : ℝ) ^ k) := by
      funext k; rw [pow_add, mul_comm]
    rw [hfun]
    exact hmul
  have htsum : (∑' k : ℕ, ENNReal.ofReal ((3 / 4 : ℝ) ^ (k + 20))) =
      ENNReal.ofReal ((3 / 4 : ℝ) ^ 20 * 4) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable, hsum.tsum_eq]
  rw [htsum]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- If an event `Bad` has `volume Bad < 1`, there exists `t ∈ [0, 1)` outside `Bad`. -/
@[category API, AMS 11]
lemma exists_mem_Ico_notMem_of_volume_lt_one {Bad : Set ℝ} (hvol : volume Bad < 1) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, t ∉ Bad := by
  by_contra hall
  push Not at hall
  have hsub : Set.Ico (0 : ℝ) 1 ⊆ Bad := fun t ht => hall t ht
  have h1 : (1 : ENNReal) ≤ volume Bad := by
    have hv : volume (Set.Ico (0 : ℝ) 1) = 1 := by simp [Real.volume_Ico]
    rw [← hv]
    exact measure_mono hsub
  exact not_lt_of_ge h1 hvol

/-- The `b0`-half of an infinite set `W` under Rademacher parameter `t`. -/
def rademacherHalf (W : Set ℕ) (t : ℝ) (b0 : Bool) : Set ℕ :=
  {x | ∃ n : ℕ, rBit n t = b0 ∧ x = Nat.nth (· ∈ W) n}

@[category API, AMS 11]
lemma rademacherHalf_subset {W : Set ℕ} (hW : W.Infinite) (t : ℝ) (b0 : Bool) :
    rademacherHalf W t b0 ⊆ W := by
  rintro x ⟨n, _, rfl⟩
  exact Nat.nth_mem_of_infinite hW n

@[category API, AMS 11]
lemma rademacherHalf_disjoint {W : Set ℕ} (hW : W.Infinite) (t : ℝ) :
    Disjoint (rademacherHalf W t false) (rademacherHalf W t true) := by
  rw [Set.disjoint_left]
  rintro x ⟨n₁, h1, rfl⟩ ⟨n₂, h2, hEq⟩
  have hn : n₁ = n₂ := Nat.nth_injective hW hEq
  subst hn
  rw [h1] at h2
  exact Bool.false_ne_true h2

@[category API, AMS 11]
lemma rademacherHalf_union {W : Set ℕ} (hW : W.Infinite) (t : ℝ) :
    rademacherHalf W t false ∪ rademacherHalf W t true = W := by
  classical
  ext x
  constructor
  · rintro (h | h)
    · exact rademacherHalf_subset hW t false h
    · exact rademacherHalf_subset hW t true h
  · intro hx
    let n := Nat.count (· ∈ W) x
    have hxn : Nat.nth (· ∈ W) n = x := Nat.nth_count (p := (· ∈ W)) hx
    cases hb : rBit n t
    · exact Or.inl ⟨n, hb, hxn.symm⟩
    · exact Or.inr ⟨n, hb, hxn.symm⟩

/-- Index-set correspondence: pulling back a finite subset `F ⊆ W` along `Nat.nth (· ∈ W)`. -/
noncomputable def idxFinset (W : Set ℕ) [DecidablePred (· ∈ W)] (F : Finset ℕ) : Finset ℕ :=
  F.image (Nat.count (· ∈ W))

@[category API, AMS 11]
lemma idxFinset_card {W : Set ℕ} [DecidablePred (· ∈ W)] {F : Finset ℕ} (hFW : (F : Set ℕ) ⊆ W) :
    (idxFinset W F).card = F.card := by
  refine Finset.card_image_of_injOn (fun x hx y hy hEq => ?_)
  have hxW : x ∈ W := hFW hx
  have hyW : y ∈ W := hFW hy
  calc x = Nat.nth (· ∈ W) (Nat.count (· ∈ W) x) := (Nat.nth_count (p := (· ∈ W)) hxW).symm
    _ = Nat.nth (· ∈ W) (Nat.count (· ∈ W) y) := by rw [hEq]
    _ = y := Nat.nth_count (p := (· ∈ W)) hyW

@[category API, AMS 11]
lemma card_filter_rademacherHalf {W : Set ℕ} [DecidablePred (· ∈ W)] (hW : W.Infinite) {F : Finset ℕ}
    (hFW : (F : Set ℕ) ⊆ W) (t : ℝ) (b0 : Bool) [DecidablePred (· ∈ rademacherHalf W t b0)] :
    (F.filter (fun x => x ∈ rademacherHalf W t b0)).card =
      ((idxFinset W F).filter (fun n => rBit n t = b0)).card := by
  refine Finset.card_bij (fun x _ => Nat.count (· ∈ W) x) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxF, ⟨n, hbn, hxEq⟩⟩
    have hcnt : Nat.count (· ∈ W) x = n := by
      rw [hxEq]; exact Nat.count_nth_of_infinite (p := (· ∈ W)) hW n
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxF, rfl⟩, ?_⟩
    rwa [hcnt]
  · intro x hx y hy hEq
    have hxW : x ∈ W := hFW (Finset.mem_filter.mp hx).1
    have hyW : y ∈ W := hFW (Finset.mem_filter.mp hy).1
    calc x = Nat.nth (· ∈ W) (Nat.count (· ∈ W) x) := (Nat.nth_count (p := (· ∈ W)) hxW).symm
      _ = Nat.nth (· ∈ W) (Nat.count (· ∈ W) y) := by rw [hEq]
      _ = y := Nat.nth_count (p := (· ∈ W)) hyW
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnImg, hbn⟩
    rcases Finset.mem_image.mp hnImg with ⟨x, hxF, rfl⟩
    have hxW : x ∈ W := hFW hxF
    refine ⟨x, Finset.mem_filter.mpr ⟨hxF, ⟨Nat.count (· ∈ W) x, hbn,
      (Nat.nth_count (p := (· ∈ W)) hxW).symm⟩⟩, rfl⟩

@[category API, AMS 11]
lemma mem_H1_rademacherHalf_iff {W : Set ℕ} (hW : W.Infinite) (t : ℝ) (b0 : Bool) (θ : ℝ) :
    θ ∈ H1 (rademacherHalf W t b0) ↔
      Summable (fun n : ℕ => if rBit n t = b0 then distInt ((Nat.nth (· ∈ W) n : ℕ) * θ) else 0) := by
  classical
  let S : Set ℕ := {n : ℕ | rBit n t = b0}
  let e : S ≃ rademacherHalf W t b0 :=
    Equiv.ofBijective
      (fun n => ⟨Nat.nth (· ∈ W) n.val, ⟨n.val, n.property, rfl⟩⟩)
      ⟨fun a b h => Subtype.ext (Nat.nth_injective hW (congrArg Subtype.val h)),
       fun ⟨x, n, hn, hx⟩ => ⟨⟨n, hn⟩, Subtype.ext hx.symm⟩⟩
  have h1 : θ ∈ H1 (rademacherHalf W t b0) ↔
      Summable (fun n : S => distInt ((Nat.nth (· ∈ W) n.val : ℕ) * θ)) :=
    (Equiv.summable_iff e).symm
  have h2 := summable_subtype_iff_indicator (s := S)
    (f := fun n : ℕ => distInt ((Nat.nth (· ∈ W) n : ℕ) * θ))
  rw [h1]
  refine h2.trans (Iff.of_eq (congrArg Summable ?_))
  funext n
  by_cases hn : rBit n t = b0
  · simp [Set.indicator, S, hn]
  · simp [Set.indicator, S, hn]

@[category API, AMS 11]
lemma not_mem_H1_rademacherHalf_of_mem_other {W : Set ℕ} (hW : W.Infinite) (t : ℝ)
    {θ : ℝ} (hnot : θ ∉ H1 W) (hmem : θ ∈ H1 (rademacherHalf W t false)) :
    θ ∉ H1 (rademacherHalf W t true) := by
  intro hmem2
  apply hnot
  rw [H1_iff_enum hW]
  have h1 := (mem_H1_rademacherHalf_iff hW t false θ).mp hmem
  have h2 := (mem_H1_rademacherHalf_iff hW t true θ).mp hmem2
  have hadd := h1.add h2
  convert hadd using 1
  funext n
  cases rBit n t <;> simp

/-- Volume of the countable bad event `{t ∈ [0, 1) | ∃ θ ∈ Θ, θ ∈ H1 (rademacherHalf W t b0)}` is `0`
when `Θ` is countable and disjoint from `H1 W`. -/
@[category API, AMS 11]
lemma volume_exists_mem_H1_rademacherHalf_eq_zero {W : Set ℕ} (hW : W.Infinite)
    {Θ : Set ℝ} (hCount : Θ.Countable) (hDisj : ∀ θ ∈ Θ, θ ∉ H1 W) (b0 : Bool) :
    volume {t ∈ Set.Ico (0 : ℝ) 1 | ∃ θ ∈ Θ, θ ∈ H1 (rademacherHalf W t b0)} = 0 := by
  classical
  have : Countable Θ := Set.countable_coe_iff.mp hCount
  have hsub : {t ∈ Set.Ico (0 : ℝ) 1 | ∃ θ ∈ Θ, θ ∈ H1 (rademacherHalf W t b0)} ⊆
      ⋃ θ : Θ, {t ∈ Set.Ico (0 : ℝ) 1 |
        Summable (fun n : ℕ => if rBit n t = b0 then distInt ((Nat.nth (· ∈ W) n : ℕ) * θ.val) else 0)} := by
    rintro t ⟨ht, θ, hθΘ, hθH1⟩
    exact Set.mem_iUnion.mpr ⟨⟨θ, hθΘ⟩, ht, (mem_H1_rademacherHalf_iff hW t b0 θ).mp hθH1⟩
  have hzero : ∀ θ : Θ,
      volume {t ∈ Set.Ico (0 : ℝ) 1 |
        Summable (fun n : ℕ => if rBit n t = b0 then distInt ((Nat.nth (· ∈ W) n : ℕ) * θ.val) else 0)} = 0 := by
    intro θ
    refine volume_rBit_summable_eq_zero (fun _ => distInt_nonneg _) (fun _ => distInt_le_half _) ?_ b0
    rw [← H1_iff_enum hW]
    exact hDisj θ.val θ.property
  refine nonpos_iff_eq_zero.mp ?_
  calc volume {t ∈ Set.Ico (0 : ℝ) 1 | ∃ θ ∈ Θ, θ ∈ H1 (rademacherHalf W t b0)}
      ≤ volume (⋃ θ : Θ, {t ∈ Set.Ico (0 : ℝ) 1 |
          Summable (fun n : ℕ => if rBit n t = b0 then distInt ((Nat.nth (· ∈ W) n : ℕ) * θ.val) else 0)}) :=
        measure_mono hsub
    _ ≤ ∑' θ : Θ, volume {t ∈ Set.Ico (0 : ℝ) 1 |
          Summable (fun n : ℕ => if rBit n t = b0 then distInt ((Nat.nth (· ∈ W) n : ℕ) * θ.val) else 0)} :=
        measure_iUnion_le _
    _ = 0 := by simp_rw [hzero]; simp

end BinarySplit

/- ## Module 5: Eggleston Countability and Burr–Erdős Syndeticity -/

section EgglestonSyndetic

open Filter Set

/- ### Lemma 5.1: Eggleston's Countability Lemma -/

/-- If `x` is strictly within `1/2` of an integer `k`, then `round x = k`. -/
@[category API, AMS 11]
lemma round_eq_of_abs_sub_lt_half {x : ℝ} {k : ℤ} (h : |x - k| < 1 / 2) :
    round x = k := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ |((round x - k : ℤ) : ℝ)| := by
    have : 1 ≤ |round x - k| := Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast this
  have htri : |((round x - k : ℤ) : ℝ)| ≤ |x - (round x : ℝ)| + |x - k| := by
    push_cast
    have heq : (round x : ℝ) - k = (x - k) - (x - round x) := by ring
    rw [heq]
    linarith [abs_sub (x - k) (x - round x)]
  have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  linarith

/-- **Eggleston's Lemma (Lemma 5.1)**:
If `V ⊆ ℕ` is infinite with positive elements and meets `(2^k, 2^(k+1)]` for every `k ≥ k0`,
then `H2 V` is countable (and hence `H1 V` is also countable). -/
@[category API, AMS 11]
theorem countable_H2_of_dyadic_nonempty {V : Set ℕ} (hInf : V.Infinite)
    (hPos : ∀ v ∈ V, 0 < v) {k0 : ℕ}
    (hDyad : ∀ k ≥ k0, (V ∩ Set.Ioc (2 ^ k) (2 ^ (k + 1))).Nonempty) :
    (H2 V).Countable := by
  classical
  let e : ℕ → ℕ := Nat.nth (· ∈ V)
  have hmono : StrictMono e := Nat.nth_strictMono hInf
  have hmem : ∀ n, e n ∈ V := Nat.nth_mem_of_infinite hInf
  have hpos_e : ∀ n, 0 < e n := fun n => hPos (e n) (hmem n)
  have hcnt_nth : ∀ n, Nat.count (· ∈ V) (e n) = n :=
    Nat.count_nth_of_infinite (p := (· ∈ V)) hInf
  -- Pick x0 ∈ V ∩ (2^k0, 2^(k0+1)] to anchor the bounded-ratio threshold n0
  obtain ⟨x0, hx0V, hx0_gt, _⟩ := hDyad k0 le_rfl
  let n0 : ℕ := Nat.count (· ∈ V) x0
  have he_n0 : e n0 = x0 := Nat.nth_count hx0V
  -- For all n ≥ n0, e (n + 1) ≤ 4 * e n
  have hratio : ∀ n ≥ n0, e (n + 1) ≤ 4 * e n := by
    intro n hn
    have hen_gt : 2 ^ k0 < e n := lt_of_lt_of_le hx0_gt (he_n0 ▸ hmono.monotone hn)
    let k := Nat.log 2 (e n)
    have hlog_le : 2 ^ k ≤ e n := Nat.pow_log_le_self 2 (by have := hpos_e n; omega)
    have hlog_lt : e n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (e n)
    have hk_ge : k0 ≤ k := by
      by_contra hlt
      have h1 : k + 1 ≤ k0 := by omega
      have h2 : 2 ^ (k + 1) ≤ 2 ^ k0 := Nat.pow_le_pow_right (by norm_num) h1
      omega
    obtain ⟨y, hyV, hy_gt, hy_le⟩ := hDyad (k + 1) (by omega)
    have hen_lt_y : e n < y := lt_trans hlog_lt hy_gt
    have hcnt_lt : n < Nat.count (· ∈ V) y := by
      have := Nat.count_strict_mono (hmem n) hen_lt_y
      rwa [hcnt_nth n] at this
    have he_le_y : e (n + 1) ≤ y := by
      have hyn : e (Nat.count (· ∈ V) y) = y := Nat.nth_count (p := (· ∈ V)) hyV
      have := hmono.monotone (Nat.succ_le_of_lt hcnt_lt)
      rwa [hyn] at this
    have hpow : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by
      rw [pow_succ, pow_succ]; ring
    omega
  -- Deterministic recurrence determining `round (e (N + j) * θ)` from `(N, a0)`
  let recSeq : ℕ → ℤ → ℕ → ℤ := fun N a0 =>
    Nat.rec a0 (fun j prev => round (((e (N + j + 1) : ℝ) / (e (N + j) : ℝ)) * (prev : ℝ)))
  -- For every θ ∈ H2 V, choose N ≥ n0 such that ∀ n ≥ N, distInt (e n * θ) < 1 / 10
  have hexN : ∀ θ : H2 V, ∃ N : ℕ, n0 ≤ N ∧ ∀ n ≥ N, distInt ((e n : ℕ) * θ.1) < 1 / 10 := by
    rintro ⟨θ, hθ⟩
    have hsum : Summable (fun n : ℕ => (distInt ((e n : ℕ) * θ)) ^ 2) :=
      (H2_iff_enum hInf θ).mp hθ
    have htend : Tendsto (fun n : ℕ => (distInt ((e n : ℕ) * θ)) ^ 2) atTop (nhds 0) :=
      hsum.tendsto_atTop_zero
    have hev := (Metric.tendsto_atTop.mp htend) (1 / 100) (by norm_num)
    obtain ⟨M, hM⟩ := hev
    refine ⟨max M n0, le_max_right _ _, fun n hn => ?_⟩
    have hdist := hM n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdist
    have hnn := distInt_nonneg ((e n : ℕ) * θ)
    nlinarith
  -- Define injection H2 V → ℕ × ℤ
  let f : H2 V → ℕ × ℤ := fun θ =>
    let N := Classical.choose (hexN θ)
    (N, round ((e N : ℝ) * θ.1))
  have hf_rec : ∀ (θ : H2 V) (j : ℕ),
      round ((e ((f θ).1 + j) : ℝ) * θ.1) = recSeq (f θ).1 (f θ).2 j := by
    intro θ j
    have hspec := Classical.choose_spec (hexN θ)
    have hN_ge : n0 ≤ (f θ).1 := hspec.1
    have hsmall : ∀ n ≥ (f θ).1, distInt ((e n : ℕ) * θ.1) < 1 / 10 := hspec.2
    induction j with
    | zero =>
      simp [recSeq, f]
    | succ j ih =>
      set N := (f θ).1
      set a0 := (f θ).2
      change round ((e (N + j + 1) : ℝ) * θ.1) =
        round (((e (N + j + 1) : ℝ) / (e (N + j) : ℝ)) * (Int.cast (recSeq N a0 j) : ℝ))
      rw [← ih]
      set aj : ℤ := round ((e (N + j) : ℝ) * θ.1)
      set aj1 : ℤ := round ((e (N + j + 1) : ℝ) * θ.1)
      set rj : ℝ := (e (N + j + 1) : ℝ) / (e (N + j) : ℝ)
      have hej_pos : (0 : ℝ) < (e (N + j) : ℝ) := by exact_mod_cast hpos_e (N + j)
      have hrj_nn : 0 ≤ rj := by positivity
      have hrj_le : rj ≤ 4 := by
        dsimp [rj]
        rw [div_le_iff₀ hej_pos]
        exact_mod_cast hratio (N + j) (by omega)
      have hdiff_id : rj * (aj : ℝ) - (aj1 : ℝ) =
          rj * ((aj : ℝ) - (e (N + j) : ℝ) * θ.1) +
            ((e (N + j + 1) : ℝ) * θ.1 - (aj1 : ℝ)) := by
        have hmul : rj * (e (N + j) : ℝ) = (e (N + j + 1) : ℝ) := by
          dsimp [rj]; exact div_mul_cancel₀ _ (ne_of_gt hej_pos)
        calc rj * (aj : ℝ) - (aj1 : ℝ)
            = rj * ((aj : ℝ) - (e (N + j) : ℝ) * θ.1) +
                ((rj * (e (N + j) : ℝ)) * θ.1 - (aj1 : ℝ)) := by ring
          _ = rj * ((aj : ℝ) - (e (N + j) : ℝ) * θ.1) +
                ((e (N + j + 1) : ℝ) * θ.1 - (aj1 : ℝ)) := by rw [hmul]
      have hsm1 : |(aj : ℝ) - (e (N + j) : ℝ) * θ.1| < 1 / 10 := by
        rw [abs_sub_comm]
        exact hsmall (N + j) (by omega)
      have hsm2 : |(e (N + j + 1) : ℝ) * θ.1 - (aj1 : ℝ)| < 1 / 10 :=
        hsmall (N + j + 1) (by omega)
      have hlt_half : |rj * (aj : ℝ) - (aj1 : ℝ)| < 1 / 2 := by
        rw [hdiff_id]
        calc |rj * ((aj : ℝ) - (e (N + j) : ℝ) * θ.1) +
                ((e (N + j + 1) : ℝ) * θ.1 - (aj1 : ℝ))|
            ≤ |rj * ((aj : ℝ) - (e (N + j) : ℝ) * θ.1)| +
                |(e (N + j + 1) : ℝ) * θ.1 - (aj1 : ℝ)| := abs_add_le _ _
          _ = rj * |(aj : ℝ) - (e (N + j) : ℝ) * θ.1| +
                |(e (N + j + 1) : ℝ) * θ.1 - (aj1 : ℝ)| := by
                  rw [abs_mul, abs_of_nonneg hrj_nn]
          _ < 4 * (1 / 10) + 1 / 10 := by nlinarith [abs_nonneg ((aj : ℝ) - (e (N + j) : ℝ) * θ.1)]
          _ = 1 / 2 := by norm_num
      exact (round_eq_of_abs_sub_lt_half hlt_half).symm
  have hf_inj : Function.Injective f := by
    intro θ₁ θ₂ hEq
    have hN : (f θ₁).1 = (f θ₂).1 := congrArg Prod.fst hEq
    have ha : (f θ₁).2 = (f θ₂).2 := congrArg Prod.snd hEq
    apply Subtype.ext
    by_contra hne
    have hpos_diff : 0 < |θ₁.1 - θ₂.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / |θ₁.1 - θ₂.1|)
    have hround_eq : round ((e ((f θ₁).1 + j) : ℝ) * θ₁.1) =
        round ((e ((f θ₁).1 + j) : ℝ) * θ₂.1) := by
      rw [hf_rec θ₁ j, hN, ha, ← hf_rec θ₂ j]
    set N := (f θ₁).1
    have hbound : (e (N + j) : ℝ) * |θ₁.1 - θ₂.1| ≤ 1 := by
      have h1 : |(e (N + j) : ℝ) * θ₁.1 - (round ((e (N + j) : ℝ) * θ₁.1) : ℝ)| ≤ 1 / 2 :=
        abs_sub_round _
      have h2 : |(e (N + j) : ℝ) * θ₂.1 - (round ((e (N + j) : ℝ) * θ₂.1) : ℝ)| ≤ 1 / 2 :=
        abs_sub_round _
      rw [← hround_eq] at h2
      have hsub : (e (N + j) : ℝ) * (θ₁.1 - θ₂.1) =
          ((e (N + j) : ℝ) * θ₁.1 - (round ((e (N + j) : ℝ) * θ₁.1) : ℝ)) -
          ((e (N + j) : ℝ) * θ₂.1 - (round ((e (N + j) : ℝ) * θ₁.1) : ℝ)) := by ring
      calc (e (N + j) : ℝ) * |θ₁.1 - θ₂.1|
          = |(e (N + j) : ℝ) * (θ₁.1 - θ₂.1)| := by
            rw [abs_mul, Nat.abs_cast]
        _ ≤ |(e (N + j) : ℝ) * θ₁.1 - (round ((e (N + j) : ℝ) * θ₁.1) : ℝ)| +
            |(e (N + j) : ℝ) * θ₂.1 - (round ((e (N + j) : ℝ) * θ₁.1) : ℝ)| := by
            rw [hsub]; exact abs_sub _ _
        _ ≤ 1 := by linarith
    have he_ge : (j : ℝ) ≤ (e (N + j) : ℝ) := by
      have : j ≤ e (N + j) := le_trans (Nat.le_add_left j N) (hmono.id_le (N + j))
      exact_mod_cast this
    have hgt1 : 1 < (j : ℝ) * |θ₁.1 - θ₂.1| := (div_lt_iff₀ hpos_diff).mp hj
    nlinarith
  exact Set.countable_coe_iff.mp hf_inj.countable

/- ### Lemma 5.2: Burr–Erdős Syndeticity Lemma -/

/-- Auxiliary finite-prefix gap induction for subset sums:
if `s n ≤ (∑ i ∈ range n, s i) + K` for all `n`, then every `m ≤ ∑ i ∈ range n, s i`
is approximated from below within `K` by a subset sum of `{s 0, ..., s (n - 1)}`. -/
@[category API, AMS 11]
lemma burr_erdos_prefix_approx (s : ℕ → ℕ) (K : ℕ)
    (hstep : ∀ n : ℕ, s n ≤ (∑ i ∈ Finset.range n, s i) + K) :
    ∀ (n m : ℕ), m ≤ ∑ i ∈ Finset.range n, s i →
      ∃ F ⊆ Finset.range n, (∑ i ∈ F, s i) ≤ m ∧ m ≤ (∑ i ∈ F, s i) + K := by
  intro n
  induction n with
  | zero =>
    intro m hm
    simp only [Finset.range_zero, Finset.sum_empty, Nat.le_zero] at hm
    subst hm
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  | succ n ih =>
    intro m hm
    set P := ∑ i ∈ Finset.range n, s i
    rw [Finset.sum_range_succ] at hm
    by_cases h1 : m ≤ P
    · obtain ⟨F, hFsub, hFle, hFge⟩ := ih m h1
      exact ⟨F, hFsub.trans (Finset.range_mono (Nat.le_succ n)), hFle, hFge⟩
    · by_cases h2 : m < s n
      · refine ⟨Finset.range n, Finset.range_mono (Nat.le_succ n), by omega, ?_⟩
        have := hstep n
        omega
      · obtain ⟨F, hFsub, hFle, hFge⟩ := ih (m - s n) (by omega)
        have hnF : n ∉ F := fun h => by
          have := Finset.mem_range.mp (hFsub h); omega
        refine ⟨insert n F, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxF
          · exact Finset.mem_range.mpr (Nat.lt_succ_self x)
          · exact Finset.range_mono (Nat.le_succ n) (hFsub hxF)
        · rw [Finset.sum_insert hnF]; omega
        · rw [Finset.sum_insert hnF]; omega

/-- **Burr–Erdős Syndeticity Lemma (Lemma 5.2)**:
If `S ⊆ ℕ` contains at least 2 distinct elements in `(2^k, 2^(k+1)]` for every `k ≥ k0`,
then `subsetSums S` is syndetic with gap `2 ^ (k0 + 1)`:
`∀ m : ℕ, ∃ w ∈ subsetSums S, m ≤ w ∧ w ≤ m + 2 ^ (k0 + 1)`. -/
@[category API, AMS 11]
theorem syndetic_subsetSums_of_two_per_dyadic {S : Set ℕ} {k0 : ℕ}
    (hTwo : ∀ k ≥ k0, ∃ x y : ℕ, x ∈ S ∧ y ∈ S ∧
      2 ^ k < x ∧ x < y ∧ y ≤ 2 ^ (k + 1)) :
    ∀ m : ℕ, ∃ w ∈ subsetSums S, m ≤ w ∧ w ≤ m + 2 ^ (k0 + 1) := by
  classical
  let x : ℕ → ℕ := fun j => Classical.choose (hTwo (k0 + j) (Nat.le_add_right k0 j))
  let y : ℕ → ℕ := fun j => Classical.choose (Classical.choose_spec (hTwo (k0 + j) (Nat.le_add_right k0 j)))
  have hxy : ∀ j, x j ∈ S ∧ y j ∈ S ∧ 2 ^ (k0 + j) < x j ∧ x j < y j ∧ y j ≤ 2 ^ (k0 + j + 1) :=
    fun j => Classical.choose_spec (Classical.choose_spec (hTwo (k0 + j) (Nat.le_add_right k0 j)))
  let s : ℕ → ℕ := fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)
  have hs_mem : ∀ n, s n ∈ S := by
    intro n; dsimp [s]; split_ifs
    · exact (hxy (n / 2)).1
    · exact (hxy (n / 2)).2.1
  have hs_pos : ∀ n, 1 ≤ s n := by
    intro n
    have hpow : 1 ≤ 2 ^ (k0 + n / 2) := Nat.one_le_pow _ _ (by norm_num)
    have hspec := hxy (n / 2)
    dsimp [s]; split_ifs <;> omega
  have hs_strict : StrictMono s := by
    refine strictMono_nat_of_lt_succ (fun n => ?_)
    dsimp [s]
    by_cases hpar : n % 2 = 0
    · have hpar1 : (n + 1) % 2 ≠ 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [if_pos hpar, if_neg hpar1, hdiv]
      exact (hxy (n / 2)).2.2.2.1
    · have hpar1 : (n + 1) % 2 = 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [if_neg hpar, if_pos hpar1, hdiv]
      have h1 := (hxy (n / 2)).2.2.2.2
      have h2 := (hxy (n / 2 + 1)).2.2.1
      have hadd : k0 + (n / 2 + 1) = k0 + n / 2 + 1 := by omega
      rw [hadd] at h2
      omega
  -- Geometric lower bound on even partial sums: 2^(k0+1) + ∑_{i < 2*j} s i ≥ 2^(k0+j+1)
  have heven_lb : ∀ j : ℕ, 2 ^ (k0 + j + 1) ≤ (∑ i ∈ Finset.range (2 * j), s i) + 2 ^ (k0 + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hr : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
      rw [hr, Finset.sum_range_succ, Finset.sum_range_succ]
      have hs0 : s (2 * j) = x j := by
        dsimp [s]
        rw [if_pos (by omega), Nat.mul_div_right j (by norm_num)]
      have hs1 : s (2 * j + 1) = y j := by
        dsimp [s]
        have hdiv : (2 * j + 1) / 2 = j := by omega
        rw [if_neg (by omega), hdiv]
      rw [hs0, hs1]
      have hx_gt := (hxy j).2.2.1
      have hy_gt := (hxy j).2.2.2.1
      have hpow1 : 2 ^ (k0 + (j + 1) + 1) = 2 ^ (k0 + j + 1) + 2 ^ (k0 + j + 1) := by
        rw [show k0 + (j + 1) + 1 = (k0 + j + 1) + 1 by omega, pow_succ]; ring
      have hpow2 : 2 ^ (k0 + j + 1) = 2 ^ (k0 + j) + 2 ^ (k0 + j) := by
        rw [pow_succ]; ring
      omega
  -- Verify Burr–Erdős step condition s n ≤ P n + 2^(k0 + 1)
  have hstep : ∀ n : ℕ, s n ≤ (∑ i ∈ Finset.range n, s i) + 2 ^ (k0 + 1) := by
    intro n
    have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hPmono : ∑ i ∈ Finset.range (2 * (n / 2)), s i ≤ ∑ i ∈ Finset.range n, s i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono h1)
    have hsn_le : s n ≤ 2 ^ (k0 + n / 2 + 1) := by
      have hspec := hxy (n / 2)
      dsimp [s]; split_ifs <;> omega
    have hlb := heven_lb (n / 2)
    omega
  -- Conclude syndeticity for every m : ℕ
  intro m
  set K := 2 ^ (k0 + 1)
  have hPge : m + K ≤ ∑ i ∈ Finset.range (m + K), s i := by
    calc m + K = ∑ _i ∈ Finset.range (m + K), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (m + K), s i := Finset.sum_le_sum (fun i _ => hs_pos i)
  obtain ⟨F, _, hFle, hFge⟩ := burr_erdos_prefix_approx s K hstep (m + K) (m + K) hPge
  refine ⟨∑ i ∈ F, s i, ?_, by omega, hFle⟩
  refine ⟨F.image s, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    exact hs_mem i
  · exact (Finset.sum_image (f := fun z : ℕ => z) (fun a _ b _ h => hs_strict.injective h)).symm

end EgglestonSyndetic

end Erdos876Disproof

/- ## Part A: Five-Way Partition Theorem -/

namespace Erdos876PartA

open Filter Set MeasureTheory Erdos876Disproof

/-- Distance to the nearest integer: `‖x‖ = |x - round x|`. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- Helper: an unbounded set of naturals is infinite. -/
@[category API, AMS 11]
private lemma infinite_of_dyadic_nonempty {S : Set ℕ} {k0 : ℕ}
    (h : ∀ k ≥ k0, (S ∩ Set.Ioc (2 ^ k) (2 ^ (k + 1))).Nonempty) : S.Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  obtain ⟨x, hxS, hxgt, _⟩ := h (max k0 N) (le_max_left _ _)
  refine ⟨x, hxS, ?_⟩
  have h1 : N < 2 ^ (max k0 N) :=
    lt_of_le_of_lt (le_max_right k0 N) (Nat.lt_two_pow_self)
  omega

/-- Helper: dyadic intervals `(2^k, 2^(k+1)]` are pairwise disjoint. -/
@[category API, AMS 11]
private lemma eq_of_mem_dyadic_Ioc {k₁ k₂ x : ℕ}
    (h₁ : x ∈ Set.Ioc (2 ^ k₁) (2 ^ (k₁ + 1)))
    (h₂ : x ∈ Set.Ioc (2 ^ k₂) (2 ^ (k₂ + 1))) : k₁ = k₂ := by
  rcases h₁ with ⟨h1a, h1b⟩
  rcases h₂ with ⟨h2a, h2b⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- Helper: extracting 5 strictly increasing elements from a finset of cardinality `≥ 5`. -/
@[category API, AMS 11]
private lemma exists_five_strict_of_card_ge_five {F : Finset ℕ} (hcard : 5 ≤ F.card) :
    ∃ a0 a1 a2 a3 a4 : ℕ,
      a0 ∈ F ∧ a1 ∈ F ∧ a2 ∈ F ∧ a3 ∈ F ∧ a4 ∈ F ∧
      a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 := by
  have hne0 : F.Nonempty := Finset.card_pos.mp (by omega)
  let a0 := F.min' hne0
  have ha0 : a0 ∈ F := Finset.min'_mem F hne0
  let F1 := F.erase a0
  have hc1 : 4 ≤ F1.card := by have : F1.card = F.card - 1 := Finset.card_erase_of_mem ha0; omega
  have hne1 : F1.Nonempty := Finset.card_pos.mp (by omega)
  let a1 := F1.min' hne1
  have ha1' : a1 ∈ F1 := Finset.min'_mem F1 hne1
  have ha1 : a1 ∈ F := (Finset.mem_erase.mp ha1').2
  have hlt01 : a0 < a1 := lt_of_le_of_ne (Finset.min'_le F a1 ha1) (Ne.symm (Finset.mem_erase.mp ha1').1)
  let F2 := F1.erase a1
  have hc2 : 3 ≤ F2.card := by have : F2.card = F1.card - 1 := Finset.card_erase_of_mem ha1'; omega
  have hne2 : F2.Nonempty := Finset.card_pos.mp (by omega)
  let a2 := F2.min' hne2
  have ha2'' : a2 ∈ F2 := Finset.min'_mem F2 hne2
  have ha2' : a2 ∈ F1 := (Finset.mem_erase.mp ha2'').2
  have ha2 : a2 ∈ F := (Finset.mem_erase.mp ha2').2
  have hlt12 : a1 < a2 := lt_of_le_of_ne (Finset.min'_le F1 a2 ha2') (Ne.symm (Finset.mem_erase.mp ha2'').1)
  let F3 := F2.erase a2
  have hc3 : 2 ≤ F3.card := by have : F3.card = F2.card - 1 := Finset.card_erase_of_mem ha2''; omega
  have hne3 : F3.Nonempty := Finset.card_pos.mp (by omega)
  let a3 := F3.min' hne3
  have ha3''' : a3 ∈ F3 := Finset.min'_mem F3 hne3
  have ha3'' : a3 ∈ F2 := (Finset.mem_erase.mp ha3''').2
  have ha3' : a3 ∈ F1 := (Finset.mem_erase.mp ha3'').2
  have ha3 : a3 ∈ F := (Finset.mem_erase.mp ha3').2
  have hlt23 : a2 < a3 := lt_of_le_of_ne (Finset.min'_le F2 a3 ha3'') (Ne.symm (Finset.mem_erase.mp ha3''').1)
  let F4 := F3.erase a3
  have hc4 : 1 ≤ F4.card := by have : F4.card = F3.card - 1 := Finset.card_erase_of_mem ha3'''; omega
  have hne4 : F4.Nonempty := Finset.card_pos.mp (by omega)
  let a4 := F4.min' hne4
  have ha4'''' : a4 ∈ F4 := Finset.min'_mem F4 hne4
  have ha4''' : a4 ∈ F3 := (Finset.mem_erase.mp ha4'''').2
  have ha4'' : a4 ∈ F2 := (Finset.mem_erase.mp ha4''').2
  have ha4' : a4 ∈ F1 := (Finset.mem_erase.mp ha4'').2
  have ha4 : a4 ∈ F := (Finset.mem_erase.mp ha4').2
  have hlt34 : a3 < a4 := lt_of_le_of_ne (Finset.min'_le F3 a4 ha4''') (Ne.symm (Finset.mem_erase.mp ha4'''').1)
  exact ⟨a0, a1, a2, a3, a4, ha0, ha1, ha2, ha3, ha4, hlt01, hlt12, hlt23, hlt34⟩

/-- Helper: volume of a union of Chernoff bad events indexed by `ℕ`, when sizes grow as `≥ j + 20`. -/
@[category API, AMS 11]
private lemma volume_iUnion_chernoff_lt {W : Set ℕ} [DecidablePred (· ∈ W)] {F : ℕ → Finset ℕ}
    (hFW : ∀ j, (F j : Set ℕ) ⊆ W) (hSize : ∀ j, j + 20 ≤ (F j).card) (b0 : Bool) :
    volume (⋃ j : ℕ, {t ∈ Set.Ico (0 : ℝ) 1 |
      10 * ((idxFinset W (F j)).filter (fun n => rBit n t = b0)).card ≤ (idxFinset W (F j)).card})
      < ENNReal.ofReal (1 / 10) := by
  have hterm : ∀ j : ℕ,
      volume {t ∈ Set.Ico (0 : ℝ) 1 |
        10 * ((idxFinset W (F j)).filter (fun n => rBit n t = b0)).card ≤ (idxFinset W (F j)).card}
      ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ (j + 20)) := by
    intro j
    have h1 := volume_rBit_chernoff_le (idxFinset W (F j)) b0
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [idxFinset_card (hFW j)]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hSize j)
  calc volume (⋃ j : ℕ, _)
      ≤ ∑' j : ℕ, volume _ := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((3 / 4 : ℝ) ^ (j + 20)) := ENNReal.tsum_le_tsum hterm
    _ < ENNReal.ofReal (1 / 10) := tsum_three_fourths_shift_lt

/-- **Main Part A Theorem**:
Every infinite subset-sum-free set `A` with eventually `gap A n < n` yields a rescaled
subset-sum-free set `B` and five pairwise disjoint subsets `U, B₁, B₂, R, C_irr ⊆ B`
with all properties required for Part B's Hartman–Griesmer contradiction. -/
@[category API, AMS 11]
theorem exists_good_partition
    {A : Set ℕ} (hInf : A.Infinite) (hSSF : IsSubsetSumFree A)
    (hGap : ∀ᶠ n : ℕ in Filter.atTop, gap A n < n) :
    ∃ (B U B₁ B₂ R C_irr : Set ℕ) (K : ℕ),
      IsSubsetSumFree B ∧
      U ⊆ B ∧ B₁ ⊆ B ∧ B₂ ⊆ B ∧ R ⊆ B ∧ C_irr ⊆ B ∧
      Disjoint U B₁ ∧ Disjoint U B₂ ∧ Disjoint U R ∧ Disjoint U C_irr ∧
      Disjoint B₁ B₂ ∧ Disjoint B₁ R ∧ Disjoint B₁ C_irr ∧
      Disjoint B₂ R ∧ Disjoint B₂ C_irr ∧ Disjoint R C_irr ∧
      R.Infinite ∧
      C_irr.Infinite ∧
      (∀ M ≥ 1, ∀ r : ℕ, ∃ s ∈ subsetSums U, s ≡ r [MOD M]) ∧
      (∀ m : ℕ, ∃ w ∈ subsetSums B₁, m ≤ w ∧ w ≤ m + K) ∧
      (∀ m : ℕ, ∃ w ∈ subsetSums B₂, m ≤ w ∧ w ≤ m + K) ∧
      ({θ : ℝ | Summable (fun c : C_irr => distToInt ((c : ℕ) * θ) ^ 2)}).Countable ∧
      (∀ θ : ℝ, Irrational θ → ¬ Summable (fun c : C_irr => distToInt ((c : ℕ) * θ))) := by
  classical
  -- Step 1: Divisibility reduction (Module 1, C0 = 200)
  obtain ⟨B, hBInf, hBSSF, hBGap, hBnondiv⟩ := divisibility_reduction hInf hSSF hGap 200
  have hBpos : ∀ b ∈ B, 0 < b := fun b hb => (hBSSF b hb).1
  -- Step 2: Dyadic growth (Module 2, k0 ≥ 60, |I k| = 200 * k)
  obtain ⟨k0, hk0_ge, hBdyad⟩ := dyadic_growth hBInf hBSSF hBGap
  -- Fix finite witness families S_d (d ≥ 2) and I_k (k ≥ k0) inside B
  let S_fam : ℕ → Finset ℕ := fun j => Classical.choose (hBnondiv (j + 2) (by omega))
  have hS_spec : ∀ j, (S_fam j : Set ℕ) ⊆ B ∧ (∀ x ∈ S_fam j, ¬ (j + 2) ∣ x) ∧
      (S_fam j).card = 200 * (j + 2) :=
    fun j => Classical.choose_spec (hBnondiv (j + 2) (by omega))
  let I_fam : ℕ → Finset ℕ := fun j => Classical.choose (hBdyad (k0 + j) (Nat.le_add_right k0 j))
  have hI_spec : ∀ j, (I_fam j : Set ℕ) ⊆ B ∩ Set.Ioc (2 ^ (k0 + j)) (2 ^ (k0 + j + 1)) ∧
      (I_fam j).card = 200 * (k0 + j) :=
    fun j => Classical.choose_spec (hBdyad (k0 + j) (Nat.le_add_right k0 j))
  -- Step 3 (Split 1): B = V1 ⊔ W1
  let E1 : Set ℝ := ⋃ j : ℕ, {t ∈ Set.Ico (0 : ℝ) 1 | ∀ n ∈ idxFinset B (I_fam j), rBit n t = true}
  let E2 : Set ℝ := ⋃ j : ℕ, {t ∈ Set.Ico (0 : ℝ) 1 |
    10 * ((idxFinset B (S_fam j)).filter (fun n => rBit n t = true)).card ≤ (idxFinset B (S_fam j)).card}
  let E3 : Set ℝ := ⋃ j : ℕ, {t ∈ Set.Ico (0 : ℝ) 1 |
    10 * ((idxFinset B (I_fam j)).filter (fun n => rBit n t = true)).card ≤ (idxFinset B (I_fam j)).card}
  have hE1_lt : volume E1 < ENNReal.ofReal (1 / 10) := by
    have hterm : ∀ j : ℕ,
        volume {t ∈ Set.Ico (0 : ℝ) 1 | ∀ n ∈ idxFinset B (I_fam j), rBit n t = true} ≤
          ENNReal.ofReal ((3 / 4 : ℝ) ^ (j + 20)) := by
      intro j
      have h1 := volume_rBit_all_true_le (idxFinset B (I_fam j))
      rw [idxFinset_card (fun x hx => ((hI_spec j).1 hx).1), (hI_spec j).2] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      calc (1 / 2 : ℝ) ^ (200 * (k0 + j))
          ≤ (3 / 4 : ℝ) ^ (200 * (k0 + j)) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ (3 / 4 : ℝ) ^ (j + 20) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc volume E1 ≤ ∑' j : ℕ, volume _ := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((3 / 4 : ℝ) ^ (j + 20)) := ENNReal.tsum_le_tsum hterm
      _ < ENNReal.ofReal (1 / 10) := tsum_three_fourths_shift_lt
  have hE2_lt : volume E2 < ENNReal.ofReal (1 / 10) :=
    volume_iUnion_chernoff_lt (fun j => (hS_spec j).1) (fun j => by rw [(hS_spec j).2.2]; omega) true
  have hE3_lt : volume E3 < ENNReal.ofReal (1 / 10) :=
    volume_iUnion_chernoff_lt (fun j x hx => ((hI_spec j).1 hx).1)
      (fun j => by rw [(hI_spec j).2]; omega) true
  have hBad1_lt : volume (E1 ∪ E2 ∪ E3) < 1 := by
    have hsum_lt : ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) < 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    calc volume (E1 ∪ E2 ∪ E3)
        ≤ volume (E1 ∪ E2) + volume E3 := measure_union_le _ _
      _ ≤ volume E1 + volume E2 + volume E3 := add_le_add (measure_union_le _ _) le_rfl
      _ < ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) :=
          ENNReal.add_lt_add (ENNReal.add_lt_add hE1_lt hE2_lt) hE3_lt
      _ < 1 := hsum_lt
  obtain ⟨t0, ht0_mem, ht0_not⟩ := exists_mem_Ico_notMem_of_volume_lt_one hBad1_lt
  let V1 : Set ℕ := rademacherHalf B t0 false
  let W1 : Set ℕ := rademacherHalf B t0 true
  have hV1_sub : V1 ⊆ B := rademacherHalf_subset hBInf t0 false
  have hW1_sub : W1 ⊆ B := rademacherHalf_subset hBInf t0 true
  have hV1_W1_disj : Disjoint V1 W1 := rademacherHalf_disjoint hBInf t0
  -- V1 meets every dyadic block k ≥ k0
  have hV1_dyad : ∀ k ≥ k0, (V1 ∩ Set.Ioc (2 ^ k) (2 ^ (k + 1))).Nonempty := by
    intro k hk
    set j := k - k0
    have hkj : k0 + j = k := by omega
    have hnotE1 : t0 ∉ E1 := fun h => ht0_not (Or.inl (Or.inl h))
    have hnot_all : ¬ ∀ n ∈ idxFinset B (I_fam j), rBit n t0 = true := by
      intro hall
      exact hnotE1 (Set.mem_iUnion.mpr ⟨j, ht0_mem, hall⟩)
    push Not at hnot_all
    rcases hnot_all with ⟨n, hnIdx, hbit_ne⟩
    have hbit_false : rBit n t0 = false := by cases h : rBit n t0 <;> simp_all
    rcases Finset.mem_image.mp hnIdx with ⟨x, hxI, rfl⟩
    have hxB : x ∈ B := ((hI_spec j).1 hxI).1
    have hxIoc : x ∈ Set.Ioc (2 ^ k) (2 ^ (k + 1)) := by
      rw [← hkj]; exact ((hI_spec j).1 hxI).2
    have hxV1 : x ∈ V1 := ⟨Nat.count (· ∈ B) x, hbit_false, (Nat.nth_count (p := (· ∈ B)) hxB).symm⟩
    exact ⟨x, hxV1, hxIoc⟩
  have hV1_inf : V1.Infinite := infinite_of_dyadic_nonempty hV1_dyad
  -- Eggleston countability of H2 V1, hence Θ = H1 V1 ∩ Irrational is countable
  have hH2_V1_count : (H2 V1).Countable :=
    countable_H2_of_dyadic_nonempty hV1_inf (fun v hv => hBpos v (hV1_sub hv)) hV1_dyad
  let Θ : Set ℝ := H1 V1 ∩ {θ : ℝ | Irrational θ}
  have hΘ_count : Θ.Countable :=
    hH2_V1_count.mono (Set.inter_subset_left.trans (H1_subset_H2 V1))
  have hΘ_not_W1 : ∀ θ ∈ Θ, θ ∉ H1 W1 := by
    intro θ ⟨hθV1, hθIrr⟩
    have hnotB : θ ∉ H1 B := not_mem_H1_of_irrational hBInf hBGap hθIrr
    exact not_mem_H1_rademacherHalf_of_mem_other hBInf t0 hnotB hθV1
  -- Extract S1_fam (card 20*(j+2)) and I1_fam (card 20*(k0+j)) inside W1
  have hW1_S : ∀ j : ℕ, ∃ S : Finset ℕ, (S : Set ℕ) ⊆ W1 ∧
      (∀ x ∈ S, ¬ (j + 2) ∣ x) ∧ S.card = 20 * (j + 2) := by
    intro j
    have hnotE2 : t0 ∉ E2 := fun h => ht0_not (Or.inl (Or.inr h))
    have hgt : (idxFinset B (S_fam j)).card <
        10 * ((idxFinset B (S_fam j)).filter (fun n => rBit n t0 = true)).card := by
      by_contra hle
      push Not at hle
      exact hnotE2 (Set.mem_iUnion.mpr ⟨j, ht0_mem, hle⟩)
    rw [idxFinset_card (hS_spec j).1, ← card_filter_rademacherHalf hBInf (hS_spec j).1 t0 true,
        (hS_spec j).2.2] at hgt
    change 200 * (j + 2) < 10 * ((S_fam j).filter (fun x => x ∈ W1)).card at hgt
    obtain ⟨S, hSsub, hScard⟩ :=
      Finset.exists_subset_card_eq (s := (S_fam j).filter (fun x => x ∈ W1)) (by omega : 20 * (j + 2) ≤ _)
    refine ⟨S, fun x hx => (Finset.mem_filter.mp (hSsub hx)).2,
      fun x hx => (hS_spec j).2.1 x (Finset.mem_filter.mp (hSsub hx)).1, hScard⟩
  have hW1_I : ∀ j : ℕ, ∃ I : Finset ℕ,
      (I : Set ℕ) ⊆ W1 ∩ Set.Ioc (2 ^ (k0 + j)) (2 ^ (k0 + j + 1)) ∧ I.card = 20 * (k0 + j) := by
    intro j
    have hnotE3 : t0 ∉ E3 := fun h => ht0_not (Or.inr h)
    have hgt : (idxFinset B (I_fam j)).card <
        10 * ((idxFinset B (I_fam j)).filter (fun n => rBit n t0 = true)).card := by
      by_contra hle
      push Not at hle
      exact hnotE3 (Set.mem_iUnion.mpr ⟨j, ht0_mem, hle⟩)
    have hIsubB : (I_fam j : Set ℕ) ⊆ B := fun x hx => ((hI_spec j).1 hx).1
    rw [idxFinset_card hIsubB, ← card_filter_rademacherHalf hBInf hIsubB t0 true,
        (hI_spec j).2] at hgt
    change 200 * (k0 + j) < 10 * ((I_fam j).filter (fun x => x ∈ W1)).card at hgt
    obtain ⟨I, hIsub, hIcard⟩ :=
      Finset.exists_subset_card_eq (s := (I_fam j).filter (fun x => x ∈ W1)) (by omega : 20 * (k0 + j) ≤ _)
    refine ⟨I, fun x hx => ⟨(Finset.mem_filter.mp (hIsub hx)).2,
      ((hI_spec j).1 (Finset.mem_filter.mp (hIsub hx)).1).2⟩, hIcard⟩
  let S1_fam : ℕ → Finset ℕ := fun j => Classical.choose (hW1_S j)
  have hS1_spec : ∀ j, (S1_fam j : Set ℕ) ⊆ W1 ∧ (∀ x ∈ S1_fam j, ¬ (j + 2) ∣ x) ∧
      (S1_fam j).card = 20 * (j + 2) := fun j => Classical.choose_spec (hW1_S j)
  let I1_fam : ℕ → Finset ℕ := fun j => Classical.choose (hW1_I j)
  have hI1_spec : ∀ j, (I1_fam j : Set ℕ) ⊆ W1 ∩ Set.Ioc (2 ^ (k0 + j)) (2 ^ (k0 + j + 1)) ∧
      (I1_fam j).card = 20 * (k0 + j) := fun j => Classical.choose_spec (hW1_I j)
  have hW1_inf : W1.Infinite := by
    refine infinite_of_dyadic_nonempty (k0 := k0) (fun k hk => ?_)
    set j := k - k0
    have hkj : k0 + j = k := by omega
    have hne : (I1_fam j).Nonempty := Finset.card_pos.mp (by rw [(hI1_spec j).2]; omega)
    obtain ⟨x, hx⟩ := hne
    have hx' := (hI1_spec j).1 hx
    rw [hkj] at hx'
    exact ⟨x, hx'⟩
  -- Step 4 (Split 2): W1 = U ⊔ W2
  let EA : Set ℝ := ⋃ j : ℕ, {t ∈ Set.Ico (0 : ℝ) 1 |
    10 * ((idxFinset W1 (S1_fam j)).filter (fun n => rBit n t = false)).card ≤ (idxFinset W1 (S1_fam j)).card}
  let EB : Set ℝ := ⋃ j : ℕ, {t ∈ Set.Ico (0 : ℝ) 1 |
    10 * ((idxFinset W1 (I1_fam j)).filter (fun n => rBit n t = true)).card ≤ (idxFinset W1 (I1_fam j)).card}
  let EC : Set ℝ := {t ∈ Set.Ico (0 : ℝ) 1 | ∃ θ ∈ Θ, θ ∈ H1 (rademacherHalf W1 t true)}
  have hEA_lt : volume EA < ENNReal.ofReal (1 / 10) :=
    volume_iUnion_chernoff_lt (fun j => (hS1_spec j).1) (fun j => by rw [(hS1_spec j).2.2]; omega) false
  have hEB_lt : volume EB < ENNReal.ofReal (1 / 10) :=
    volume_iUnion_chernoff_lt (fun j x hx => ((hI1_spec j).1 hx).1)
      (fun j => by rw [(hI1_spec j).2]; omega) true
  have hEC_zero : volume EC = 0 :=
    volume_exists_mem_H1_rademacherHalf_eq_zero hW1_inf hΘ_count hΘ_not_W1 true
  have hBad2_lt : volume (EA ∪ EB ∪ EC) < 1 := by
    have hsum_lt : ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) + 0 < 1 := by
      rw [add_zero, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    calc volume (EA ∪ EB ∪ EC)
        ≤ volume (EA ∪ EB) + volume EC := measure_union_le _ _
      _ ≤ volume EA + volume EB + volume EC := add_le_add (measure_union_le _ _) le_rfl
      _ = volume EA + volume EB + 0 := by rw [hEC_zero]
      _ < ENNReal.ofReal (1 / 10) + ENNReal.ofReal (1 / 10) + 0 := by
          rw [add_zero, add_zero]; exact ENNReal.add_lt_add hEA_lt hEB_lt
      _ < 1 := hsum_lt
  obtain ⟨t1, ht1_mem, ht1_not⟩ := exists_mem_Ico_notMem_of_volume_lt_one hBad2_lt
  let U : Set ℕ := rademacherHalf W1 t1 false
  let W2 : Set ℕ := rademacherHalf W1 t1 true
  have hU_sub_W1 : U ⊆ W1 := rademacherHalf_subset hW1_inf t1 false
  have hW2_sub_W1 : W2 ⊆ W1 := rademacherHalf_subset hW1_inf t1 true
  have hU_W2_disj : Disjoint U W2 := rademacherHalf_disjoint hW1_inf t1
  -- U covers all residues mod M for every M ≥ 1
  have hU_mod : ∀ M ≥ 1, ∀ r : ℕ, ∃ s ∈ subsetSums U, s ≡ r [MOD M] := by
    intro M hM r
    have hUd : ∀ d : ℕ, 2 ≤ d → ∃ Ud : Finset ℕ, (Ud : Set ℕ) ⊆ U ∧
        (∀ x ∈ Ud, ¬ d ∣ x) ∧ d - 1 ≤ Ud.card := by
      intro d hd
      set j := d - 2
      have hjd : j + 2 = d := by omega
      have hnotEA : t1 ∉ EA := fun h => ht1_not (Or.inl (Or.inl h))
      have hgt : (idxFinset W1 (S1_fam j)).card <
          10 * ((idxFinset W1 (S1_fam j)).filter (fun n => rBit n t1 = false)).card := by
        by_contra hle
        push Not at hle
        exact hnotEA (Set.mem_iUnion.mpr ⟨j, ht1_mem, hle⟩)
      rw [idxFinset_card (hS1_spec j).1, ← card_filter_rademacherHalf hW1_inf (hS1_spec j).1 t1 false,
          (hS1_spec j).2.2] at hgt
      change 20 * (j + 2) < 10 * ((S1_fam j).filter (fun x => x ∈ U)).card at hgt
      refine ⟨(S1_fam j).filter (fun x => x ∈ U), fun x hx => (Finset.mem_filter.mp hx).2,
        fun x hx => ?_, by omega⟩
      have hnd := (hS1_spec j).2.1 x (Finset.mem_filter.mp hx).1
      rwa [hjd] at hnd
    let Ufam : ℕ → Finset ℕ := fun d => if h : 2 ≤ d then Classical.choose (hUd d h) else ∅
    let SM : Finset ℕ := (Finset.Icc 2 M).biUnion Ufam
    have hSM_sub : (SM : Set ℕ) ⊆ U := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨d, hd, hxU⟩
      have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
      dsimp [Ufam] at hxU
      rw [dif_pos hd2] at hxU
      exact (Classical.choose_spec (hUd d hd2)).1 hxU
    have hSM_cov : ∀ d : ℕ, 2 ≤ d → d ∣ M → d - 1 ≤ (SM.filter (fun x => ¬ d ∣ x)).card := by
      intro d hd hdvd
      have hdle : d ≤ M := Nat.le_of_dvd (by omega) hdvd
      have hspec := Classical.choose_spec (hUd d hd)
      have hsub_filt : Classical.choose (hUd d hd) ⊆ SM.filter (fun x => ¬ d ∣ x) := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd, hdle⟩, ?_⟩,
          hspec.2.1 x hx⟩
        dsimp [Ufam]; rw [dif_pos hd]; exact hx
      exact hspec.2.2.trans (Finset.card_le_card hsub_filt)
    obtain ⟨F, hFSM, hFmod⟩ := subsetSums_mod_eq_univ hM hSM_cov (r : ZMod M)
    refine ⟨∑ x ∈ F, x, ⟨F, fun x hx => hSM_sub (hFSM hx), rfl⟩, ?_⟩
    exact (ZMod.natCast_eq_natCast_iff _ _ M).mp hFmod
  -- Extract I2_fam (card 2*(k0+j)) inside W2, and note Θ is disjoint from H1 W2
  have hΘ_not_W2 : ∀ θ ∈ Θ, θ ∉ H1 W2 := by
    intro θ hθ hmem
    have hnotEC : t1 ∉ EC := fun h => ht1_not (Or.inr h)
    exact hnotEC ⟨ht1_mem, θ, hθ, hmem⟩
  have hW2_I : ∀ j : ℕ, ∃ I : Finset ℕ,
      (I : Set ℕ) ⊆ W2 ∩ Set.Ioc (2 ^ (k0 + j)) (2 ^ (k0 + j + 1)) ∧ I.card = 2 * (k0 + j) := by
    intro j
    have hnotEB : t1 ∉ EB := fun h => ht1_not (Or.inl (Or.inr h))
    have hgt : (idxFinset W1 (I1_fam j)).card <
        10 * ((idxFinset W1 (I1_fam j)).filter (fun n => rBit n t1 = true)).card := by
      by_contra hle
      push Not at hle
      exact hnotEB (Set.mem_iUnion.mpr ⟨j, ht1_mem, hle⟩)
    have hI1sub : (I1_fam j : Set ℕ) ⊆ W1 := fun x hx => ((hI1_spec j).1 hx).1
    rw [idxFinset_card hI1sub, ← card_filter_rademacherHalf hW1_inf hI1sub t1 true,
        (hI1_spec j).2] at hgt
    change 20 * (k0 + j) < 10 * ((I1_fam j).filter (fun x => x ∈ W2)).card at hgt
    obtain ⟨I, hIsub, hIcard⟩ :=
      Finset.exists_subset_card_eq (s := (I1_fam j).filter (fun x => x ∈ W2)) (by omega : 2 * (k0 + j) ≤ _)
    refine ⟨I, fun x hx => ⟨(Finset.mem_filter.mp (hIsub hx)).2,
      ((hI1_spec j).1 (Finset.mem_filter.mp (hIsub hx)).1).2⟩, hIcard⟩
  let I2_fam : ℕ → Finset ℕ := fun j => Classical.choose (hW2_I j)
  have hI2_spec : ∀ j, (I2_fam j : Set ℕ) ⊆ W2 ∩ Set.Ioc (2 ^ (k0 + j)) (2 ^ (k0 + j + 1)) ∧
      (I2_fam j).card = 2 * (k0 + j) := fun j => Classical.choose_spec (hW2_I j)
  have hW2_inf : W2.Infinite := by
    refine infinite_of_dyadic_nonempty (k0 := k0) (fun k hk => ?_)
    set j := k - k0
    have hkj : k0 + j = k := by omega
    have hne : (I2_fam j).Nonempty := Finset.card_pos.mp (by rw [(hI2_spec j).2]; omega)
    obtain ⟨x, hx⟩ := hne
    have hx' := (hI2_spec j).1 hx
    rw [hkj] at hx'
    exact ⟨x, hx'⟩
  -- Step 5 (Split 3): W2 = W3 ⊔ C2
  let ED : Set ℝ := ⋃ j : ℕ, {t ∈ Set.Ico (0 : ℝ) 1 |
    10 * ((idxFinset W2 (I2_fam j)).filter (fun n => rBit n t = false)).card ≤ (idxFinset W2 (I2_fam j)).card}
  let EE : Set ℝ := {t ∈ Set.Ico (0 : ℝ) 1 | ∃ θ ∈ Θ, θ ∈ H1 (rademacherHalf W2 t true)}
  have hED_lt : volume ED < ENNReal.ofReal (1 / 10) :=
    volume_iUnion_chernoff_lt (fun j x hx => ((hI2_spec j).1 hx).1)
      (fun j => by rw [(hI2_spec j).2]; omega) false
  have hEE_zero : volume EE = 0 :=
    volume_exists_mem_H1_rademacherHalf_eq_zero hW2_inf hΘ_count hΘ_not_W2 true
  have hBad3_lt : volume (ED ∪ EE) < 1 := by
    have h10 : ENNReal.ofReal (1 / 10) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    calc volume (ED ∪ EE)
        ≤ volume ED + volume EE := measure_union_le _ _
      _ = volume ED := by rw [hEE_zero, add_zero]
      _ < ENNReal.ofReal (1 / 10) := hED_lt
      _ < 1 := h10
  obtain ⟨t2, ht2_mem, ht2_not⟩ := exists_mem_Ico_notMem_of_volume_lt_one hBad3_lt
  let W3 : Set ℕ := rademacherHalf W2 t2 false
  let C2 : Set ℕ := rademacherHalf W2 t2 true
  have hW3_sub_W2 : W3 ⊆ W2 := rademacherHalf_subset hW2_inf t2 false
  have hC2_sub_W2 : C2 ⊆ W2 := rademacherHalf_subset hW2_inf t2 true
  have hW3_C2_disj : Disjoint W3 C2 := rademacherHalf_disjoint hW2_inf t2
  have hΘ_not_C2 : ∀ θ ∈ Θ, θ ∉ H1 C2 := by
    intro θ hθ hmem
    have hnotEE : t2 ∉ EE := fun h => ht2_not (Or.inr h)
    exact hnotEE ⟨ht2_mem, θ, hθ, hmem⟩
  -- Every dyadic block k ≥ k0 has ≥ 5 elements of W3
  have hW3_five : ∀ j : ℕ, ∃ a0 a1 a2 a3 a4 : ℕ,
      a0 ∈ W3 ∧ a1 ∈ W3 ∧ a2 ∈ W3 ∧ a3 ∈ W3 ∧ a4 ∈ W3 ∧
      2 ^ (k0 + j) < a0 ∧ a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧ a4 ≤ 2 ^ (k0 + j + 1) := by
    intro j
    have hnotED : t2 ∉ ED := fun h => ht2_not (Or.inl h)
    have hgt : (idxFinset W2 (I2_fam j)).card <
        10 * ((idxFinset W2 (I2_fam j)).filter (fun n => rBit n t2 = false)).card := by
      by_contra hle
      push Not at hle
      exact hnotED (Set.mem_iUnion.mpr ⟨j, ht2_mem, hle⟩)
    have hI2sub : (I2_fam j : Set ℕ) ⊆ W2 := fun x hx => ((hI2_spec j).1 hx).1
    rw [idxFinset_card hI2sub, ← card_filter_rademacherHalf hW2_inf hI2sub t2 false,
        (hI2_spec j).2] at hgt
    change 2 * (k0 + j) < 10 * ((I2_fam j).filter (fun x => x ∈ W3)).card at hgt
    have hge5 : 5 ≤ ((I2_fam j).filter (fun x => x ∈ W3)).card := by omega
    obtain ⟨a0, a1, a2, a3, a4, h0, h1, h2, h3, h4, hlt01, hlt12, hlt23, hlt34⟩ :=
      exists_five_strict_of_card_ge_five hge5
    have h0' := Finset.mem_filter.mp h0
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    have h3' := Finset.mem_filter.mp h3
    have h4' := Finset.mem_filter.mp h4
    exact ⟨a0, a1, a2, a3, a4, h0'.2, h1'.2, h2'.2, h3'.2, h4'.2,
      ((hI2_spec j).1 h0'.1).2.1, hlt01, hlt12, hlt23, hlt34, ((hI2_spec j).1 h4'.1).2.2⟩
  -- Step 6: Deterministic slice of W3 into B1, B2, R, and set C_irr = V1 ∪ C2
  let tup : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ := fun j =>
    let h := hW3_five j
    let a0 := Classical.choose h
    let a1 := Classical.choose (Classical.choose_spec h)
    let a2 := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    let a3 := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
    let a4 := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))))
    (a0, a1, a2, a3, a4)
  have htup : ∀ j : ℕ,
      let t := tup j
      t.1 ∈ W3 ∧ t.2.1 ∈ W3 ∧ t.2.2.1 ∈ W3 ∧ t.2.2.2.1 ∈ W3 ∧ t.2.2.2.2 ∈ W3 ∧
      2 ^ (k0 + j) < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2.1 ∧
      t.2.2.2.1 < t.2.2.2.2 ∧ t.2.2.2.2 ≤ 2 ^ (k0 + j + 1) := by
    intro j
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hW3_five j)))))
  let B1 : Set ℕ := {x | ∃ j : ℕ, x = (tup j).1 ∨ x = (tup j).2.1}
  let B2 : Set ℕ := {x | ∃ j : ℕ, x = (tup j).2.2.1 ∨ x = (tup j).2.2.2.1}
  let R : Set ℕ := {x | ∃ j : ℕ, x = (tup j).2.2.2.2}
  let C_irr : Set ℕ := V1 ∪ C2
  let K : ℕ := 2 ^ (k0 + 1)
  -- Containment relations
  have hB1_W3 : B1 ⊆ W3 := by
    rintro x ⟨j, rfl | rfl⟩
    · exact (htup j).1
    · exact (htup j).2.1
  have hB2_W3 : B2 ⊆ W3 := by
    rintro x ⟨j, rfl | rfl⟩
    · exact (htup j).2.2.1
    · exact (htup j).2.2.2.1
  have hR_W3 : R ⊆ W3 := by
    rintro x ⟨j, rfl⟩
    exact (htup j).2.2.2.2.1
  have hW3_W1 : W3 ⊆ W1 := hW3_sub_W2.trans hW2_sub_W1
  have hW3_B : W3 ⊆ B := hW3_W1.trans hW1_sub
  have hU_B : U ⊆ B := hU_sub_W1.trans hW1_sub
  have hB1_B : B1 ⊆ B := hB1_W3.trans hW3_B
  have hB2_B : B2 ⊆ B := hB2_W3.trans hW3_B
  have hR_B : R ⊆ B := hR_W3.trans hW3_B
  have hC2_W1 : C2 ⊆ W1 := hC2_sub_W2.trans hW2_sub_W1
  have hC_irr_B : C_irr ⊆ B := Set.union_subset hV1_sub (hC2_W1.trans hW1_sub)
  -- All 10 pairwise disjointness relations
  have hU_W3 : Disjoint U W3 := hU_W2_disj.mono_right hW3_sub_W2
  have hU_B1 : Disjoint U B1 := hU_W3.mono_right hB1_W3
  have hU_B2 : Disjoint U B2 := hU_W3.mono_right hB2_W3
  have hU_R : Disjoint U R := hU_W3.mono_right hR_W3
  have hU_C_irr : Disjoint U C_irr :=
    Disjoint.union_right (hV1_W1_disj.symm.mono_left hU_sub_W1) (hU_W2_disj.mono_right hC2_sub_W2)
  have hW3_C_irr : Disjoint W3 C_irr :=
    Disjoint.union_right (hV1_W1_disj.symm.mono_left hW3_W1) hW3_C2_disj
  have hB1_C_irr : Disjoint B1 C_irr := hW3_C_irr.mono_left hB1_W3
  have hB2_C_irr : Disjoint B2 C_irr := hW3_C_irr.mono_left hB2_W3
  have hR_C_irr : Disjoint R C_irr := hW3_C_irr.mono_left hR_W3
  have hB1_B2 : Disjoint B1 B2 := by
    rw [Set.disjoint_left]
    rintro x ⟨j1, h1⟩ ⟨j2, h2⟩
    have ht1 := htup j1
    have ht2 := htup j2
    have hIoc1 : x ∈ Set.Ioc (2 ^ (k0 + j1)) (2 ^ (k0 + j1 + 1)) := by
      rcases h1 with rfl | rfl <;> exact ⟨by omega, by omega⟩
    have hIoc2 : x ∈ Set.Ioc (2 ^ (k0 + j2)) (2 ^ (k0 + j2 + 1)) := by
      rcases h2 with rfl | rfl <;> exact ⟨by omega, by omega⟩
    have hj : j1 = j2 := by
      have := eq_of_mem_dyadic_Ioc hIoc1 hIoc2; omega
    subst hj
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> omega
  have hB1_R : Disjoint B1 R := by
    rw [Set.disjoint_left]
    rintro x ⟨j1, h1⟩ ⟨j2, rfl⟩
    have ht1 := htup j1
    have ht2 := htup j2
    have hIoc1 : (tup j2).2.2.2.2 ∈ Set.Ioc (2 ^ (k0 + j1)) (2 ^ (k0 + j1 + 1)) := by
      rcases h1 with h1 | h1 <;> rw [h1] <;> exact ⟨by omega, by omega⟩
    have hIoc2 : (tup j2).2.2.2.2 ∈ Set.Ioc (2 ^ (k0 + j2)) (2 ^ (k0 + j2 + 1)) :=
      ⟨by omega, by omega⟩
    have hj : j1 = j2 := by
      have := eq_of_mem_dyadic_Ioc hIoc1 hIoc2; omega
    subst hj
    rcases h1 with h1 | h1 <;> omega
  have hB2_R : Disjoint B2 R := by
    rw [Set.disjoint_left]
    rintro x ⟨j1, h1⟩ ⟨j2, rfl⟩
    have ht1 := htup j1
    have ht2 := htup j2
    have hIoc1 : (tup j2).2.2.2.2 ∈ Set.Ioc (2 ^ (k0 + j1)) (2 ^ (k0 + j1 + 1)) := by
      rcases h1 with h1 | h1 <;> rw [h1] <;> exact ⟨by omega, by omega⟩
    have hIoc2 : (tup j2).2.2.2.2 ∈ Set.Ioc (2 ^ (k0 + j2)) (2 ^ (k0 + j2 + 1)) :=
      ⟨by omega, by omega⟩
    have hj : j1 = j2 := by
      have := eq_of_mem_dyadic_Ioc hIoc1 hIoc2; omega
    subst hj
    rcases h1 with h1 | h1 <;> omega
  -- Infinitude of R and C_irr
  have hR_inf : R.Infinite := by
    refine infinite_of_dyadic_nonempty (k0 := k0) (fun k hk => ?_)
    set j := k - k0
    have hkj : k0 + j = k := by omega
    have htj := htup j
    refine ⟨(tup j).2.2.2.2, ⟨j, rfl⟩, ?_⟩
    rw [← hkj]
    exact ⟨by omega, by omega⟩
  have hC_irr_inf : C_irr.Infinite := hV1_inf.mono Set.subset_union_left
  -- Burr–Erdős syndeticity of subsetSums B1 and subsetSums B2
  have hB1_synd : ∀ m : ℕ, ∃ w ∈ subsetSums B1, m ≤ w ∧ w ≤ m + K := by
    refine syndetic_subsetSums_of_two_per_dyadic (k0 := k0) (fun k hk => ?_)
    set j := k - k0
    have hkj : k0 + j = k := by omega
    have htj := htup j
    refine ⟨(tup j).1, (tup j).2.1, ⟨j, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩, ?_⟩
    rw [← hkj]
    exact ⟨by omega, by omega, by omega⟩
  have hB2_synd : ∀ m : ℕ, ∃ w ∈ subsetSums B2, m ≤ w ∧ w ≤ m + K := by
    refine syndetic_subsetSums_of_two_per_dyadic (k0 := k0) (fun k hk => ?_)
    set j := k - k0
    have hkj : k0 + j = k := by omega
    have htj := htup j
    refine ⟨(tup j).2.2.1, (tup j).2.2.2.1, ⟨j, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩, ?_⟩
    rw [← hkj]
    exact ⟨by omega, by omega, by omega⟩
  -- Eggleston countability of H2 C_irr
  have hC_irr_H2_count :
      ({θ : ℝ | Summable (fun c : C_irr => distToInt ((c : ℕ) * θ) ^ 2)}).Countable := by
    change (H2 C_irr).Countable
    exact hH2_V1_count.mono (H2_anti Set.subset_union_left)
  -- No irrational in H1 C_irr
  have hC_irr_no_irr :
      ∀ θ : ℝ, Irrational θ → ¬ Summable (fun c : C_irr => distToInt ((c : ℕ) * θ)) := by
    intro θ hIrr hsum
    have hH1 : θ ∈ H1 C_irr := hsum
    have hV1_mem : θ ∈ H1 V1 := H1_anti Set.subset_union_left hH1
    have hC2_mem : θ ∈ H1 C2 := H1_anti Set.subset_union_right hH1
    exact hΘ_not_C2 θ ⟨hV1_mem, hIrr⟩ hC2_mem
  exact ⟨B, U, B1, B2, R, C_irr, K,
    hBSSF, hU_B, hB1_B, hB2_B, hR_B, hC_irr_B,
    hU_B1, hU_B2, hU_R, hU_C_irr,
    hB1_B2, hB1_R, hB1_C_irr,
    hB2_R, hB2_C_irr, hR_C_irr,
    hR_inf, hC_irr_inf,
    hU_mod, hB1_synd, hB2_synd,
    hC_irr_H2_count, hC_irr_no_irr⟩

end Erdos876PartA

/- ## Part B: Hartman Measures & Griesmer Thick Sumset Contradiction -/

namespace Erdos876PartB

open Filter MeasureTheory Set
open scoped Topology BigOperators

/-- Distance from a real number to the nearest integer: `‖x‖ = |x - round x| ∈ [0, 1/2]`. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

section BasicHelpers

@[category API, AMS 11]
private lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

@[category API, AMS 11]
private lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  simpa [distToInt] using abs_sub_round x

@[category API, AMS 11]
private lemma distToInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distToInt x ≤ |x - k| := by
  by_cases h : k = round x
  · subst h; rfl
  · have h1 : (1 : ℝ) ≤ |((round x - k : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm h))
      exact_mod_cast this
    have htri : |((round x - k : ℤ) : ℝ)| ≤ |x - (round x : ℝ)| + |x - k| := by
      push_cast
      have heq : (round x : ℝ) - k = (x - k) - (x - round x) := by ring
      rw [heq]
      linarith [abs_sub (x - k) (x - round x)]
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    dsimp [distToInt]
    linarith

@[category API, AMS 11]
private lemma subsetSums_add_mem {S T : Set ℕ} (hdisj : Disjoint S T)
    {a b : ℕ} (ha : a ∈ subsetSums S) (hb : b ∈ subsetSums T) :
    a + b ∈ subsetSums (S ∪ T) := by
  rcases ha with ⟨F₁, hF₁, rfl⟩
  rcases hb with ⟨F₂, hF₂, rfl⟩
  have hFd : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp hdisj (hF₁ hx₁) (hF₂ hx₂)
  refine ⟨F₁ ∪ F₂, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_union, Set.mem_union] at hx ⊢
    exact hx.imp (fun h => hF₁ h) (fun h => hF₂ h)
  · rw [Finset.sum_union hFd]

@[category API, AMS 11]
private lemma subsetSums_mono {S T : Set ℕ} (h : S ⊆ T) : subsetSums S ⊆ subsetSums T := by
  rintro n ⟨F, hF, rfl⟩
  exact ⟨F, hF.trans h, rfl⟩

/-- Complex additive character `e(t) = exp(2π i t)`. -/
noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

@[category API, AMS 11]
private lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

@[category API, AMS 11]
private lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  simp only [eChar, Complex.ofReal_add]
  rw [mul_add, Complex.exp_add]

@[category API, AMS 11]
private lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  simp only [eChar, Complex.ofReal_intCast]
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by ring⟩

@[category API, AMS 11]
private lemma eChar_nat (n : ℕ) : eChar (n : ℝ) = 1 := by
  simpa using eChar_int (n : ℤ)

@[category API, AMS 11]
private lemma eChar_nat_mul (n : ℕ) (θ : ℝ) : eChar ((n : ℝ) * θ) = eChar θ ^ n := by
  simp only [eChar, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
  congr 1
  ring

@[category API, AMS 11]
private lemma norm_eChar (t : ℝ) : ‖eChar t‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [eChar, h, Complex.norm_exp_ofReal_mul_I]

@[category API, AMS 11]
private lemma star_eChar (t : ℝ) : starRingEnd ℂ (eChar t) = eChar (-t) := by
  simp only [eChar, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

@[category API, AMS 11]
private lemma re_eChar (t : ℝ) : (eChar t).re = Real.cos (2 * Real.pi * t) := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [eChar, h, Complex.exp_ofReal_mul_I_re]

@[category API, AMS 11]
private lemma continuous_eChar : Continuous eChar := by
  unfold eChar
  fun_prop

@[category API, AMS 11]
private lemma eChar_ne_one_of_Ioo {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : eChar θ ≠ 1 := by
  intro heq
  rw [eChar, Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hθ : (θ : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    linear_combination hn
  have hθ' : θ = (n : ℝ) := by exact_mod_cast hθ
  have h0' : (0 : ℤ) < n := by
    have : ((0 : ℤ) : ℝ) < (n : ℝ) := by simpa [hθ'] using h0
    exact_mod_cast this
  have h1' : n < (1 : ℤ) := by
    have : (n : ℝ) < ((1 : ℤ) : ℝ) := by simpa [hθ'] using h1
    exact_mod_cast this
  omega

@[category API, AMS 11]
private lemma norm_one_add_eChar_div_two (t : ℝ) :
    ‖(1 + eChar t) / 2‖ = |Real.cos (Real.pi * t)| := by
  have h1 : (1 + eChar t) / 2 =
      eChar (t / 2) * ((eChar (t / 2) + eChar (-(t / 2))) / 2) := by
    have hmul : eChar (t / 2) * eChar (-(t / 2)) = 1 := by
      rw [← eChar_add]; simp [eChar_zero]
    have hsq : eChar (t / 2) * eChar (t / 2) = eChar t := by
      rw [← eChar_add]; congr 1; ring
    calc (1 + eChar t) / 2
        = (eChar (t / 2) * eChar (-(t / 2)) + eChar (t / 2) * eChar (t / 2)) / 2 := by
          rw [hmul, hsq]
      _ = eChar (t / 2) * ((eChar (t / 2) + eChar (-(t / 2))) / 2) := by ring
  have hcos : (eChar (t / 2) + eChar (-(t / 2))) / 2 = (Real.cos (Real.pi * t) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [eChar]
    congr 1
    · congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
  rw [h1, hcos, norm_mul, norm_eChar, one_mul, Complex.norm_real, Real.norm_eq_abs]

@[category API, AMS 11]
private lemma abs_cos_pi_le_exp_neg_two_sq (x : ℝ) :
    |Real.cos (Real.pi * x)| ≤ Real.exp (-2 * distToInt x ^ 2) := by
  set u := x - (round x : ℝ)
  have hu_abs : |u| = distToInt x := rfl
  have hu_le : |u| ≤ 1 / 2 := distToInt_le_half x
  have hcos_eq : |Real.cos (Real.pi * x)| = |Real.cos (Real.pi * u)| := by
    have hx : Real.pi * x = Real.pi * u + (round x : ℤ) * Real.pi := by
      dsimp [u]; ring
    rw [hx, Real.cos_add_int_mul_pi, abs_mul]
    have hz : |((-1 : ℝ) ^ (round x))| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [hz, one_mul]
  have hsin_lb : 2 * distToInt x ≤ Real.sin (Real.pi * |u|) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h0 : 0 ≤ Real.pi * |u| := mul_nonneg hpi.le (abs_nonneg _)
    have hhalf : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith
    have hmul := Real.mul_le_sin h0 hhalf
    have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * distToInt x := by
      rw [hu_abs]; field_simp [hpi.ne']
    linarith
  have hsq : |Real.cos (Real.pi * x)| ^ 2 ≤ Real.exp (-4 * distToInt x ^ 2) := by
    rw [hcos_eq, sq_abs]
    have hcos_sq : Real.cos (Real.pi * u) ^ 2 = 1 - Real.sin (Real.pi * |u|) ^ 2 := by
      have hsin_abs : Real.sin (Real.pi * |u|) ^ 2 = Real.sin (Real.pi * u) ^ 2 := by
        rcases le_or_gt 0 u with hu | hu
        · rw [abs_of_nonneg hu]
        · rw [abs_of_neg hu, mul_neg, Real.sin_neg, neg_sq]
      rw [hsin_abs]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * u)]
    have hsin_sq : 4 * distToInt x ^ 2 ≤ Real.sin (Real.pi * |u|) ^ 2 := by
      have h0 : 0 ≤ 2 * distToInt x := by linarith [distToInt_nonneg x]
      nlinarith
    have hexp : 1 - 4 * distToInt x ^ 2 ≤ Real.exp (-4 * distToInt x ^ 2) := by
      linarith [Real.add_one_le_exp (-4 * distToInt x ^ 2)]
    linarith
  have hexp_sq : Real.exp (-2 * distToInt x ^ 2) ^ 2 = Real.exp (-4 * distToInt x ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hpos : 0 ≤ Real.exp (-2 * distToInt x ^ 2) := (Real.exp_pos _).le
  nlinarith [abs_nonneg (Real.cos (Real.pi * x))]

@[category API, AMS 11]
private lemma abs_cos_pi_le_pi_mul_distToInt_sub_half (x : ℝ) :
    |Real.cos (Real.pi * x)| ≤ Real.pi * distToInt (x - 1 / 2) := by
  set u := (x - 1 / 2) - (round (x - 1 / 2) : ℝ)
  have hx : Real.pi * x = (Real.pi * u + Real.pi / 2) + (round (x - 1 / 2) : ℤ) * Real.pi := by
    dsimp [u]; ring
  rw [hx, Real.cos_add_int_mul_pi, abs_mul]
  have hz : |((-1 : ℝ) ^ (round (x - 1 / 2)))| = 1 := by
    rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [hz, one_mul, Real.cos_add_pi_div_two, abs_neg]
  calc |Real.sin (Real.pi * u)|
      ≤ |Real.pi * u| := Real.abs_sin_le_abs
    _ = Real.pi * |u| := by rw [abs_mul, abs_of_pos Real.pi_pos]
    _ = Real.pi * distToInt (x - 1 / 2) := rfl

end BasicHelpers

/- ### Finite Probability Weights on `ℕ` -/

section FinWeights

/-- A finitely supported probability weight on `ℕ`. -/
structure FinWeight where
  supp : Finset ℕ
  w : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ w n
  zero_of_not_mem : ∀ n, n ∉ supp → w n = 0
  sum_eq_one : ∑ n ∈ supp, w n = 1

namespace FinWeight

/-- Fourier transform (trigonometric polynomial) of a finite probability weight. -/
noncomputable def hat (μ : FinWeight) (θ : ℝ) : ℂ :=
  ∑ n ∈ μ.supp, (μ.w n : ℂ) * eChar ((n : ℝ) * θ)

@[category API, AMS 11]
private lemma hat_zero (μ : FinWeight) : μ.hat 0 = 1 := by
  simp only [hat, mul_zero, eChar_zero, mul_one, ← Complex.ofReal_sum, μ.sum_eq_one,
    Complex.ofReal_one]

@[category API, AMS 11]
private lemma norm_hat_le_one (μ : FinWeight) (θ : ℝ) : ‖μ.hat θ‖ ≤ 1 := by
  calc ‖μ.hat θ‖
      ≤ ∑ n ∈ μ.supp, ‖(μ.w n : ℂ) * eChar ((n : ℝ) * θ)‖ := norm_sum_le _ _
    _ = ∑ n ∈ μ.supp, μ.w n := by
        apply Finset.sum_congr rfl
        intro n _
        rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (μ.nonneg n)]
    _ = 1 := μ.sum_eq_one

@[category API, AMS 11]
private lemma continuous_hat (μ : FinWeight) : Continuous μ.hat := by
  unfold hat
  refine continuous_finsetSum _ fun n _ => ?_
  exact continuous_const.mul (continuous_eChar.comp (continuous_const.mul continuous_id))

/-- Point mass at `0`. -/
noncomputable def delta0 : FinWeight where
  supp := {0}
  w n := if n = 0 then 1 else 0
  nonneg n := by split_ifs <;> norm_num
  zero_of_not_mem n hn := by
    simp only [Finset.mem_singleton] at hn
    simp [hn]
  sum_eq_one := by simp

@[category API, AMS 11]
private lemma hat_delta0 (θ : ℝ) : delta0.hat θ = 1 := by
  simp [hat, delta0, eChar_zero]

/-- Symmetric two-point Bernoulli weight `(δ₀ + δ_m) / 2`. -/
noncomputable def twoPoint (m : ℕ) : FinWeight where
  supp := {0, m}
  w n := (if n = 0 then (1 / 2 : ℝ) else 0) + (if n = m then (1 / 2 : ℝ) else 0)
  nonneg n := by positivity
  zero_of_not_mem n hn := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2]
  sum_eq_one := by
    rw [Finset.sum_add_distrib]
    have h0 : (0 : ℕ) ∈ ({0, m} : Finset ℕ) := by simp
    have hm : m ∈ ({0, m} : Finset ℕ) := by simp
    simp [Finset.sum_ite_eq', h0, hm]
    norm_num

@[category API, AMS 11]
private lemma hat_twoPoint (m : ℕ) (θ : ℝ) :
    (twoPoint m).hat θ = (1 + eChar ((m : ℝ) * θ)) / 2 := by
  unfold hat twoPoint
  dsimp only
  simp only [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  have h0 : (0 : ℕ) ∈ ({0, m} : Finset ℕ) := by simp
  have hm : m ∈ ({0, m} : Finset ℕ) := by simp
  have s1 : ∑ n ∈ ({0, m} : Finset ℕ),
      ((if n = 0 then (1 / 2 : ℝ) else 0 : ℝ) : ℂ) * eChar ((n : ℝ) * θ) = (1 / 2 : ℂ) := by
    have hrewrite : ∀ n : ℕ, ((if n = 0 then (1 / 2 : ℝ) else 0 : ℝ) : ℂ) * eChar ((n : ℝ) * θ) =
        if n = 0 then (1 / 2 : ℂ) * eChar ((0 : ℝ) * θ) else 0 := by
      intro n; split_ifs with h <;> simp [h]
    simp_rw [hrewrite, Finset.sum_ite_eq', h0, if_true, zero_mul, eChar_zero, mul_one]
  have s2 : ∑ n ∈ ({0, m} : Finset ℕ),
      ((if n = m then (1 / 2 : ℝ) else 0 : ℝ) : ℂ) * eChar ((n : ℝ) * θ) =
        (1 / 2 : ℂ) * eChar ((m : ℝ) * θ) := by
    have hrewrite : ∀ n : ℕ, ((if n = m then (1 / 2 : ℝ) else 0 : ℝ) : ℂ) * eChar ((n : ℝ) * θ) =
        if n = m then (1 / 2 : ℂ) * eChar ((m : ℝ) * θ) else 0 := by
      intro n; split_ifs with h <;> simp [h]
    simp_rw [hrewrite, Finset.sum_ite_eq', hm, if_true]
  rw [s1, s2]
  ring

@[category API, AMS 11]
private lemma norm_hat_twoPoint (m : ℕ) (θ : ℝ) :
    ‖(twoPoint m).hat θ‖ = |Real.cos (Real.pi * ((m : ℝ) * θ))| := by
  rw [hat_twoPoint, norm_one_add_eChar_div_two]

/-- Uniform average of point masses `δ_{s j}` for `j : Fin M`. -/
noncomputable def avg (M : ℕ) (hM : 0 < M) (s : Fin M → ℕ) : FinWeight where
  supp := Finset.univ.image s
  w n := ((Finset.univ.filter (fun j : Fin M => s j = n)).card : ℝ) / M
  nonneg n := by positivity
  zero_of_not_mem n hn := by
    have hempty : Finset.univ.filter (fun j : Fin M => s j = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ h
      exact hn (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
    simp [hempty]
  sum_eq_one := by
    rw [← Finset.sum_div]
    have hsum : ∑ n ∈ Finset.univ.image s,
        ((Finset.univ.filter (fun j : Fin M => s j = n)).card : ℝ) = (M : ℝ) := by
      norm_cast
      have hcard := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin M))) (t := Finset.univ.image s) (g := s)
        (f := fun _ => (1 : ℕ)) (fun j hj => Finset.mem_image_of_mem s hj)
      simpa using hcard
    rw [hsum, div_self (Nat.cast_ne_zero.mpr hM.ne')]

@[category API, AMS 11]
private lemma hat_avg (M : ℕ) (hM : 0 < M) (s : Fin M → ℕ) (θ : ℝ) :
    (avg M hM s).hat θ = (1 / (M : ℂ)) * ∑ j : Fin M, eChar ((s j : ℝ) * θ) := by
  unfold hat avg
  dsimp only
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin M))) (t := Finset.univ.image s) (g := s)
    (f := fun j : Fin M => eChar ((s j : ℝ) * θ)) (fun j hj => Finset.mem_image_of_mem s hj)
  rw [← hfib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hinner : ∑ j ∈ Finset.univ with s j = n, eChar ((s j : ℝ) * θ) =
      ((Finset.univ.filter (fun j : Fin M => s j = n)).card : ℂ) * eChar ((n : ℝ) * θ) := by
    calc ∑ j ∈ Finset.univ with s j = n, eChar ((s j : ℝ) * θ)
        = ∑ _j ∈ Finset.univ with s _j = n, eChar ((n : ℝ) * θ) := by
          apply Finset.sum_congr rfl
          intro j hj
          simp only [Finset.mem_filter] at hj
          rw [hj.2]
      _ = ((Finset.univ.filter (fun j : Fin M => s j = n)).card : ℂ) * eChar ((n : ℝ) * θ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hinner]
  push_cast
  ring

/-- Additive convolution of two finite probability weights. -/
noncomputable def conv (μ ν : FinWeight) : FinWeight where
  supp := (μ.supp ×ˢ ν.supp).image (fun p => p.1 + p.2)
  w n := ∑ p ∈ μ.supp ×ˢ ν.supp, if n = p.1 + p.2 then μ.w p.1 * ν.w p.2 else 0
  nonneg n := Finset.sum_nonneg fun p _ => by
    split_ifs
    · exact mul_nonneg (μ.nonneg _) (ν.nonneg _)
    · exact le_rfl
  zero_of_not_mem n hn := by
    apply Finset.sum_eq_zero
    intro p hp
    have hne : n ≠ p.1 + p.2 := by
      intro h
      exact hn (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
    simp [hne]
  sum_eq_one := by
    rw [Finset.sum_comm]
    have hinner : ∀ p ∈ μ.supp ×ˢ ν.supp,
        (∑ n ∈ (μ.supp ×ˢ ν.supp).image (fun p => p.1 + p.2),
          if n = p.1 + p.2 then μ.w p.1 * ν.w p.2 else 0) = μ.w p.1 * ν.w p.2 := by
      intro p hp
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_image_of_mem _ hp]
    rw [Finset.sum_congr rfl hinner, Finset.sum_product, ← Finset.sum_mul_sum,
      μ.sum_eq_one, ν.sum_eq_one, mul_one]

@[category API, AMS 11]
private lemma hat_conv (μ ν : FinWeight) (θ : ℝ) :
    (μ.conv ν).hat θ = μ.hat θ * ν.hat θ := by
  unfold hat conv
  dsimp only
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ p ∈ μ.supp ×ˢ ν.supp,
      (∑ n ∈ (μ.supp ×ˢ ν.supp).image (fun p => p.1 + p.2),
        ((if n = p.1 + p.2 then μ.w p.1 * ν.w p.2 else 0 : ℝ) : ℂ) * eChar ((n : ℝ) * θ)) =
      ((μ.w p.1 : ℂ) * eChar ((p.1 : ℝ) * θ)) * ((ν.w p.2 : ℂ) * eChar ((p.2 : ℝ) * θ)) := by
    intro p hp
    have hrew : ∀ n : ℕ,
        ((if n = p.1 + p.2 then μ.w p.1 * ν.w p.2 else 0 : ℝ) : ℂ) * eChar ((n : ℝ) * θ) =
        if n = p.1 + p.2 then
          ((μ.w p.1 * ν.w p.2 : ℝ) : ℂ) * eChar (((p.1 + p.2 : ℕ) : ℝ) * θ) else 0 := by
      intro n; split_ifs with h <;> simp [h]
    simp_rw [hrew, Finset.sum_ite_eq', Finset.mem_image_of_mem _ hp, if_true]
    push_cast
    rw [add_mul, eChar_add]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, Finset.sum_mul]

/-- Iterated convolution `f 0 * f 1 * ... * f (k - 1)`. -/
noncomputable def convRange : ℕ → (ℕ → FinWeight) → FinWeight
  | 0, _ => delta0
  | k + 1, f => (convRange k f).conv (f k)

@[category API, AMS 11]
private lemma hat_convRange (k : ℕ) (f : ℕ → FinWeight) (θ : ℝ) :
    (convRange k f).hat θ = ∏ i ∈ Finset.range k, (f i).hat θ := by
  induction k with
  | zero => simp [convRange, hat_delta0]
  | succ k ih =>
    rw [convRange, hat_conv, ih, Finset.prod_range_succ]

@[category API, AMS 11]
private lemma supp_convRange_twoPoint (k : ℕ) (a : ℕ → ℕ) :
    ∀ n ∈ (convRange k (fun i => twoPoint (a i))).supp,
      ∃ J ⊆ Finset.range k, n = ∑ i ∈ J, a i := by
  induction k with
  | zero =>
    intro n hn
    simp only [convRange, delta0, Finset.mem_singleton] at hn
    exact ⟨∅, Finset.empty_subset _, by simp [hn]⟩
  | succ k ih =>
    intro n hn
    simp only [convRange, conv, Finset.mem_image, Finset.mem_product] at hn
    rcases hn with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rcases ih u hu with ⟨J, hJ, rfl⟩
    simp only [twoPoint, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨J, hJ.trans (Finset.range_mono (Nat.le_succ k)), by simp⟩
    · have hk : k ∉ J := fun h => by
        have := hJ h
        simp at this
      refine ⟨insert k J, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · simp
        · exact Finset.range_mono (Nat.le_succ k) (hJ hx)
      · rw [Finset.sum_insert hk, add_comm]

end FinWeight

end FinWeights

/- ### Rational Killer `λ_r` on `subsetSums U` -/

section RationalKiller

@[category API, AMS 11]
private lemma exists_rational_killer {U : Set ℕ}
    (hMod : ∀ M ≥ 1, ∀ r : ℕ, ∃ s ∈ subsetSums U, s ≡ r [MOD M]) :
    ∃ lam : ℕ → FinWeight,
      (∀ r, ∀ n ∈ (lam r).supp, n ∈ subsetSums U) ∧
      (∀ θ ∈ Set.Ioo (0 : ℝ) 1, ¬ Irrational θ →
        Tendsto (fun r => (lam r).hat θ) atTop (nhds 0)) := by
  choose s hs_mem hs_mod using hMod
  let lam : ℕ → FinWeight := fun r =>
    FinWeight.avg (r + 1).factorial (Nat.factorial_pos (r + 1))
      (fun j => s (r + 1).factorial (Nat.factorial_pos (r + 1)) j.1)
  refine ⟨lam, ?_, ?_⟩
  · intro r n hn
    simp only [lam, FinWeight.avg, Finset.mem_image, Finset.mem_univ, true_and] at hn
    rcases hn with ⟨j, rfl⟩
    exact hs_mem _ _ _
  · intro θ hθ hnotirr
    rw [Irrational, Set.mem_range, not_not] at hnotirr
    rcases hnotirr with ⟨q, hq⟩
    have hden_pos : 0 < q.den := q.den_pos
    refine tendsto_atTop_of_eventually_const (i₀ := q.den) fun r hr => ?_
    set M := (r + 1).factorial
    have hM_pos : 0 < M := Nat.factorial_pos (r + 1)
    have hdvd : q.den ∣ M := Nat.dvd_factorial hden_pos (by omega)
    rcases hdvd with ⟨t, ht⟩
    have hMθ : eChar ((M : ℝ) * θ) = 1 := by
      rw [← hq]
      have hqt : (M : ℝ) * (q : ℝ) = ((t * q.num : ℤ) : ℝ) := by
        rw [Rat.cast_def, ht]
        push_cast
        have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
        field_simp [hd]
      rw [hqt, eChar_int]
    have hterm : ∀ j : Fin M,
        eChar ((s M hM_pos j.1 : ℝ) * θ) = eChar θ ^ j.1 := by
      intro j
      have hmodj : s M hM_pos j.1 % M = j.1 := by
        have h := hs_mod M hM_pos j.1
        rw [Nat.ModEq, Nat.mod_eq_of_lt j.2] at h
        exact h
      have hdecomp : s M hM_pos j.1 = j.1 + M * (s M hM_pos j.1 / M) := by
        have := Nat.div_add_mod (s M hM_pos j.1) M
        omega
      rw [hdecomp]
      push_cast
      rw [add_mul, eChar_add, eChar_nat_mul]
      have hmul : (M : ℝ) * (s M hM_pos j.1 / M : ℕ) * θ =
          ((s M hM_pos j.1 / M : ℕ) : ℝ) * ((M : ℝ) * θ) := by ring
      rw [hmul, eChar_nat_mul, hMθ, one_pow, mul_one]
    change (FinWeight.avg M hM_pos (fun j => s M hM_pos j.1)).hat θ = 0
    rw [FinWeight.hat_avg]
    simp_rw [hterm]
    have hsum : (∑ j : Fin M, eChar θ ^ j.1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => eChar θ ^ j)]
      have hne : eChar θ - 1 ≠ 0 := sub_ne_zero.mpr (eChar_ne_one_of_Ioo hθ.1 hθ.2)
      apply mul_right_cancel₀ hne
      rw [geom_sum_mul, zero_mul, ← eChar_nat_mul, hMθ, sub_self]
    rw [hsum, mul_zero]

end RationalKiller

/- ### Irrational Killer `ν_r` on `subsetSums C_irr` (Fan Lemma 2.6) -/

section IrrationalKiller

@[category API, AMS 11]
private lemma exists_block_near_half (c : ℕ → ℕ) (θ : ℝ)
    (hdiv : ¬ Summable (fun n => distToInt ((c n : ℝ) * θ)))
    (hzero : Tendsto (fun n => distToInt ((c n : ℝ) * θ)) atTop (nhds 0))
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ I : Finset ℕ, (∀ n ∈ I, N ≤ n) ∧
      distToInt (((∑ n ∈ I, c n : ℕ) : ℝ) * θ - 1 / 2) < ε := by
  classical
  rcases Metric.tendsto_atTop.mp hzero ε hε with ⟨N₀, hN₀⟩
  set N₁ := max N N₀
  have hsmall : ∀ n ≥ N₁, distToInt ((c n : ℝ) * θ) < ε := by
    intro n hn
    have h := hN₀ n (le_trans (le_max_right N N₀) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (distToInt_nonneg _)] at h
    exact h
  let u : ℕ → ℝ := fun n => (c n : ℝ) * θ - (round ((c n : ℝ) * θ) : ℝ)
  let pos : ℕ → ℝ := fun n => max (u n) 0
  let neg : ℕ → ℝ := fun n => max (-u n) 0
  have hsplit : ∀ n, pos n + neg n = distToInt ((c n : ℝ) * θ) := by
    intro n
    dsimp only [pos, neg, distToInt, u]
    rcases le_total 0 ((c n : ℝ) * θ - (round ((c n : ℝ) * θ) : ℝ)) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
  have hnotboth : ¬ Summable pos ∨ ¬ Summable neg := by
    by_contra h
    push Not at h
    have hsum : Summable (fun n => pos n + neg n) := h.1.add h.2
    simp_rw [hsplit] at hsum
    exact hdiv hsum
  have hfind_range : ∀ (g : ℕ → ℝ), (∀ n, 0 ≤ g n) → (∀ n ≥ N₁, g n < ε) → ¬ Summable g →
      ∃ m : ℕ, 1 / 2 ≤ (∑ k ∈ Finset.range m, g (k + N₁)) ∧
        (∑ k ∈ Finset.range m, g (k + N₁)) < 1 / 2 + ε := by
    intro g hg_nonneg hg_small hg_div
    have hdiv_shift : ¬ Summable (fun k => g (k + N₁)) := by
      rwa [summable_nat_add_iff N₁]
    have hex : ∃ m : ℕ, (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.range m, g (k + N₁) := by
      by_contra h
      push Not at h
      exact hdiv_shift (summable_of_sum_range_le (fun k => hg_nonneg _) fun m => (h m).le)
    let m := Nat.find hex
    have hm_ge : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.range m, g (k + N₁) := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, Finset.range_zero, Finset.sum_empty] at hm_ge
      linarith
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hlt : ∑ k ∈ Finset.range m', g (k + N₁) < 1 / 2 :=
      not_le.mp (Nat.find_min hex (by omega))
    have hstep : g (m' + N₁) < ε := hg_small (m' + N₁) (by omega)
    refine ⟨m, hm_ge, ?_⟩
    rw [hm', Finset.sum_range_succ]
    linarith
  rcases hnotboth with hpos_div | hneg_div
  · obtain ⟨m, hm_ge, hm_lt⟩ := hfind_range pos (fun _ => le_max_right _ _) (fun n hn => by
      have hle : pos n ≤ distToInt ((c n : ℝ) * θ) := by
        dsimp only [pos, distToInt, u]
        exact max_le (le_abs_self _) (abs_nonneg _)
      exact lt_of_le_of_lt hle (hsmall n hn)) hpos_div
    let I := ((Finset.range m).filter (fun k => 0 ≤ u (k + N₁))).image (· + N₁)
    refine ⟨I, ?_, ?_⟩
    · intro n hn
      simp only [I, Finset.mem_image] at hn
      rcases hn with ⟨k, _, rfl⟩
      exact le_trans (le_max_left N N₀) (by omega)
    · have hsum_u : ∑ n ∈ I, u n = ∑ k ∈ Finset.range m, pos (k + N₁) := by
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [pos]
        split_ifs with h
        · exact (max_eq_left h).symm
        · exact (max_eq_right (le_of_not_ge h)).symm
      let K_int : ℤ := ∑ n ∈ I, round ((c n : ℝ) * θ)
      have hdiff : ((∑ n ∈ I, c n : ℕ) : ℝ) * θ - 1 / 2 - (K_int : ℝ) =
          (∑ n ∈ I, u n) - 1 / 2 := by
        simp only [K_int, u, Nat.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_sub_distrib]
        ring
      calc distToInt (((∑ n ∈ I, c n : ℕ) : ℝ) * θ - 1 / 2)
          ≤ |((∑ n ∈ I, c n : ℕ) : ℝ) * θ - 1 / 2 - (K_int : ℝ)| :=
            distToInt_le_abs_sub_int _ K_int
        _ = |(∑ k ∈ Finset.range m, pos (k + N₁)) - 1 / 2| := by rw [hdiff, hsum_u]
        _ < ε := by rw [abs_of_nonneg (by linarith)]; linarith
  · obtain ⟨m, hm_ge, hm_lt⟩ := hfind_range neg (fun _ => le_max_right _ _) (fun n hn => by
      have hle : neg n ≤ distToInt ((c n : ℝ) * θ) := by
        dsimp only [neg, distToInt, u]
        exact max_le (neg_le_abs _) (abs_nonneg _)
      exact lt_of_le_of_lt hle (hsmall n hn)) hneg_div
    let I := ((Finset.range m).filter (fun k => u (k + N₁) < 0)).image (· + N₁)
    refine ⟨I, ?_, ?_⟩
    · intro n hn
      simp only [I, Finset.mem_image] at hn
      rcases hn with ⟨k, _, rfl⟩
      exact le_trans (le_max_left N N₀) (by omega)
    · have hsum_u : ∑ n ∈ I, (-u n) = ∑ k ∈ Finset.range m, neg (k + N₁) := by
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [neg]
        split_ifs with h
        · exact (max_eq_left (by linarith)).symm
        · exact (max_eq_right (by linarith)).symm
      let K_int : ℤ := (∑ n ∈ I, round ((c n : ℝ) * θ)) - 1
      have hdiff : ((∑ n ∈ I, c n : ℕ) : ℝ) * θ - 1 / 2 - (K_int : ℝ) =
          1 / 2 - ∑ n ∈ I, (-u n) := by
        simp only [K_int, u, Nat.cast_sum, Int.cast_sub, Int.cast_sum, Int.cast_one,
          Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
        ring
      calc distToInt (((∑ n ∈ I, c n : ℕ) : ℝ) * θ - 1 / 2)
          ≤ |((∑ n ∈ I, c n : ℕ) : ℝ) * θ - 1 / 2 - (K_int : ℝ)| :=
            distToInt_le_abs_sub_int _ K_int
        _ = |1 / 2 - ∑ k ∈ Finset.range m, neg (k + N₁)| := by rw [hdiff, hsum_u]
        _ < ε := by rw [abs_of_nonpos (by linarith)]; linarith

@[category API, AMS 11]
private lemma exists_irrational_killer {C_irr : Set ℕ}
    (hCinf : C_irr.Infinite)
    (hCount : ({θ : ℝ | Summable (fun c : C_irr => distToInt ((c : ℕ) * θ) ^ 2)}).Countable)
    (hIrr : ∀ θ : ℝ, Irrational θ → ¬ Summable (fun c : C_irr => distToInt ((c : ℕ) * θ))) :
    ∃ nu : ℕ → FinWeight,
      (∀ r, ∀ n ∈ (nu r).supp, n ∈ subsetSums C_irr) ∧
      (∀ θ : ℝ, Irrational θ → Tendsto (fun r => (nu r).hat θ) atTop (nhds 0)) := by
  let c : ℕ → ℕ := Nat.nth (· ∈ C_irr)
  have hc_strict : StrictMono c := Nat.nth_strictMono hCinf
  have hc_inj : Function.Injective c := hc_strict.injective
  have hc_mem : ∀ n, c n ∈ C_irr := fun n => Nat.nth_mem_of_infinite hCinf n
  let hc_equiv : ℕ ≃ C_irr := Equiv.ofBijective (fun n => ⟨c n, hc_mem n⟩)
    ⟨fun a b h => hc_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      have hr : y ∈ Set.range c := by
        change y ∈ Set.range (Nat.nth C_irr)
        rw [Nat.range_nth_of_infinite hCinf]
        exact hy
      rcases hr with ⟨n, hn⟩
      exact ⟨n, Subtype.ext hn⟩⟩
  have hsumm_iff : ∀ (g : ℕ → ℝ),
      Summable (fun x : C_irr => g (x : ℕ)) ↔ Summable (fun n : ℕ => g (c n)) := by
    intro g
    have hcomp : (fun x : C_irr => g (x : ℕ)) ∘ hc_equiv = fun n => g (c n) := by
      funext n
      rfl
    rw [← hcomp]
    exact (Equiv.summable_iff hc_equiv).symm
  let H2irr : Set ℝ := {θ : ℝ | Irrational θ ∧ Summable (fun n => distToInt ((c n : ℝ) * θ) ^ 2)}
  have hH2_count : H2irr.Countable := by
    refine hCount.mono ?_
    intro θ hθ
    exact (hsumm_iff (fun m => distToInt ((m : ℝ) * θ) ^ 2)).mpr hθ.2
  have hIrr_nat : ∀ θ : ℝ, Irrational θ → ¬ Summable (fun n => distToInt ((c n : ℝ) * θ)) := by
    intro θ hθ
    rw [← hsumm_iff (fun m => distToInt ((m : ℝ) * θ))]
    exact hIrr θ hθ
  have hbase_supp : ∀ r, ∀ n ∈ (FinWeight.convRange (r + 1) (fun i => FinWeight.twoPoint (c i))).supp,
      n ∈ subsetSums (c '' Set.Iio (r + 1)) := by
    intro r n hn
    rcases FinWeight.supp_convRange_twoPoint (r + 1) c n hn with ⟨J, hJ, rfl⟩
    refine ⟨J.image c, ?_, ?_⟩
    · intro x hx
      simp only [Finset.coe_image, Set.mem_image] at hx
      rcases hx with ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_range.mp (hJ hi), rfl⟩
    · rw [Finset.sum_image (fun a _ b _ h => hc_inj h)]
  have hbase_tendsto : ∀ θ : ℝ, ¬ Summable (fun n => distToInt ((c n : ℝ) * θ) ^ 2) →
      Tendsto (fun r => ‖(FinWeight.convRange (r + 1) (fun i => FinWeight.twoPoint (c i))).hat θ‖)
        atTop (nhds 0) := by
    intro θ hdiv2
    have hnorm_le : ∀ r,
        ‖(FinWeight.convRange (r + 1) (fun i => FinWeight.twoPoint (c i))).hat θ‖ ≤
          Real.exp (-2 * ∑ i ∈ Finset.range (r + 1), distToInt ((c i : ℝ) * θ) ^ 2) := by
      intro r
      rw [FinWeight.hat_convRange, norm_prod]
      calc ∏ i ∈ Finset.range (r + 1), ‖(FinWeight.twoPoint (c i)).hat θ‖
          = ∏ i ∈ Finset.range (r + 1), |Real.cos (Real.pi * ((c i : ℝ) * θ))| := by
            apply Finset.prod_congr rfl; intro i _; exact FinWeight.norm_hat_twoPoint (c i) θ
        _ ≤ ∏ i ∈ Finset.range (r + 1), Real.exp (-2 * distToInt ((c i : ℝ) * θ) ^ 2) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _)
              (fun i _ => abs_cos_pi_le_exp_neg_two_sq _)
        _ = Real.exp (∑ i ∈ Finset.range (r + 1), (-2 * distToInt ((c i : ℝ) * θ) ^ 2)) := by
            rw [Real.exp_sum]
        _ = Real.exp (-2 * ∑ i ∈ Finset.range (r + 1), distToInt ((c i : ℝ) * θ) ^ 2) := by
            rw [Finset.mul_sum]
    have hsum_top : Tendsto (fun r => ∑ i ∈ Finset.range (r + 1), distToInt ((c i : ℝ) * θ) ^ 2)
        atTop atTop := by
      have h0 := (not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun n => sq_nonneg (distToInt ((c n : ℝ) * θ)))).mp hdiv2
      exact h0.comp (tendsto_add_atTop_nat 1)
    have hexp_zero : Tendsto
        (fun r => Real.exp (-2 * ∑ i ∈ Finset.range (r + 1), distToInt ((c i : ℝ) * θ) ^ 2))
        atTop (nhds 0) := by
      have hneg : Tendsto
          (fun r => -2 * ∑ i ∈ Finset.range (r + 1), distToInt ((c i : ℝ) * θ) ^ 2)
          atTop atBot := by
        have h2 : Tendsto (fun r => (2 : ℝ) * ∑ i ∈ Finset.range (r + 1),
            distToInt ((c i : ℝ) * θ) ^ 2) atTop atTop :=
          Tendsto.const_mul_atTop (by norm_num) hsum_top
        have := Filter.tendsto_neg_atTop_atBot.comp h2
        simpa [Function.comp_def, neg_mul] using this
      exact Real.tendsto_exp_atBot.comp hneg
    exact squeeze_zero (fun _ => norm_nonneg _) hnorm_le hexp_zero
  by_cases hne : H2irr.Nonempty
  · obtain ⟨Θ, hΘ_surj⟩ := hH2_count.exists_surjective hne
    have hblk : ∀ (r j N : ℕ), ∃ I : Finset ℕ, (∀ n ∈ I, N ≤ n) ∧
        distToInt (((∑ n ∈ I, c n : ℕ) : ℝ) * (Θ j : ℝ) - 1 / 2) < 1 / ((r : ℝ) + 1) := by
      intro r j N
      have hj := (Θ j).2
      have hzero_sq : Tendsto (fun n => distToInt ((c n : ℝ) * (Θ j : ℝ)) ^ 2) atTop (nhds 0) :=
        hj.2.tendsto_atTop_zero
      have hzero : Tendsto (fun n => distToInt ((c n : ℝ) * (Θ j : ℝ))) atTop (nhds 0) := by
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hzero_sq
        rw [Real.sqrt_zero] at hsqrt
        refine hsqrt.congr fun n => ?_
        exact Real.sqrt_sq (distToInt_nonneg _)
      exact exists_block_near_half c (Θ j : ℝ) (hIrr_nat _ hj.1) hzero N
        (1 / ((r : ℝ) + 1)) (by positivity)
    let bound : ℕ → ℕ → ℕ := fun r => Nat.rec (r + 1) fun j prev =>
      (Classical.choose (hblk r j prev)).sup id + prev + 1
    let blk : ℕ → ℕ → Finset ℕ := fun r j => Classical.choose (hblk r j (bound r j))
    have hblk_ge : ∀ r j, ∀ n ∈ blk r j, bound r j ≤ n :=
      fun r j => (Classical.choose_spec (hblk r j (bound r j))).1
    have hblk_dist : ∀ r j,
        distToInt (((∑ n ∈ blk r j, c n : ℕ) : ℝ) * (Θ j : ℝ) - 1 / 2) < 1 / ((r : ℝ) + 1) :=
      fun r j => (Classical.choose_spec (hblk r j (bound r j))).2
    have hbound_step : ∀ r j, bound r (j + 1) = (blk r j).sup id + bound r j + 1 :=
      fun _ _ => rfl
    have hbound_mono : ∀ r, StrictMono (bound r) := by
      intro r
      refine strictMono_nat_of_lt_succ fun j => ?_
      rw [hbound_step]
      omega
    have hbound_ge : ∀ r j, r + 1 ≤ bound r j := by
      intro r j
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact le_trans ih (hbound_mono r (Nat.lt_succ_self j)).le
    have hblk_lt : ∀ r j, ∀ n ∈ blk r j, n < bound r (j + 1) := by
      intro r j n hn
      have hle : n ≤ (blk r j).sup id := Finset.le_sup (f := id) hn
      rw [hbound_step]
      omega
    have hblk_disj : ∀ r, Pairwise (fun j₁ j₂ => Disjoint (blk r j₁) (blk r j₂)) := by
      intro r j₁ j₂ hne_j
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · have h1 : n < bound r (j₁ + 1) := hblk_lt r j₁ n hn₁
        have h2 : bound r (j₁ + 1) ≤ bound r j₂ := (hbound_mono r).monotone (Nat.succ_le_of_lt hlt)
        have h3 : bound r j₂ ≤ n := hblk_ge r j₂ n hn₂
        omega
      · have h1 : n < bound r (j₂ + 1) := hblk_lt r j₂ n hn₂
        have h2 : bound r (j₂ + 1) ≤ bound r j₁ := (hbound_mono r).monotone (Nat.succ_le_of_lt hgt)
        have h3 : bound r j₁ ≤ n := hblk_ge r j₁ n hn₁
        omega
    let nu₁ : ℕ → FinWeight := fun r =>
      FinWeight.convRange (r + 1) (fun i => FinWeight.twoPoint (c i))
    let nu₂ : ℕ → FinWeight := fun r =>
      FinWeight.convRange r (fun j => FinWeight.twoPoint (∑ n ∈ blk r j, c n))
    let nu : ℕ → FinWeight := fun r => (nu₁ r).conv (nu₂ r)
    refine ⟨nu, ?_, ?_⟩
    · intro r n hn
      simp only [nu, FinWeight.conv, Finset.mem_image, Finset.mem_product] at hn
      rcases hn with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hu_mem : u ∈ subsetSums (c '' Set.Iio (r + 1)) := hbase_supp r u hu
      have hv_mem : v ∈ subsetSums (c '' Set.Ici (r + 1)) := by
        rcases FinWeight.supp_convRange_twoPoint r (fun j => ∑ k ∈ blk r j, c k) v hv
          with ⟨J, _, rfl⟩
        have hJ_disj : (J : Set ℕ).PairwiseDisjoint (blk r) := fun j₁ _ j₂ _ h => hblk_disj r h
        refine ⟨(J.biUnion (blk r)).image c, ?_, ?_⟩
        · intro x hx
          simp only [Finset.coe_image, Set.mem_image] at hx
          rcases hx with ⟨k, hk, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_biUnion] at hk
          rcases hk with ⟨j, _, hkj⟩
          exact ⟨k, le_trans (hbound_ge r j) (hblk_ge r j k hkj), rfl⟩
        · rw [Finset.sum_image (fun a _ b _ h => hc_inj h), Finset.sum_biUnion hJ_disj]
      have hdisj_img : Disjoint (c '' Set.Iio (r + 1)) (c '' Set.Ici (r + 1)) := by
        rw [Set.disjoint_left]
        rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        have heq : a = b := hc_inj hab.symm
        subst heq
        simp only [Set.mem_Iio, Set.mem_Ici] at ha hb
        omega
      have hunion_sub : (c '' Set.Iio (r + 1)) ∪ (c '' Set.Ici (r + 1)) ⊆ C_irr := by
        rintro x (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact hc_mem a
      exact subsetSums_mono hunion_sub (subsetSums_add_mem hdisj_img hu_mem hv_mem)
    · intro θ hθ
      rw [tendsto_zero_iff_norm_tendsto_zero]
      by_cases h2 : Summable (fun n => distToInt ((c n : ℝ) * θ) ^ 2)
      · obtain ⟨j₀, hj₀⟩ := hΘ_surj ⟨θ, hθ, h2⟩
        have hΘ_eq : (Θ j₀ : ℝ) = θ := congrArg Subtype.val hj₀
        have hle_ev : ∀ᶠ r in atTop, ‖(nu r).hat θ‖ ≤ Real.pi / ((r : ℝ) + 1) := by
          filter_upwards [Filter.eventually_gt_atTop j₀] with r hr
          have h1_le : ‖(nu₁ r).hat θ‖ ≤ 1 := FinWeight.norm_hat_le_one _ _
          have h2_le : ‖(nu₂ r).hat θ‖ ≤
              ‖(FinWeight.twoPoint (∑ n ∈ blk r j₀, c n)).hat θ‖ := by
            rw [FinWeight.hat_convRange, norm_prod]
            have hj_mem : j₀ ∈ Finset.range r := Finset.mem_range.mpr hr
            rw [← Finset.mul_prod_erase _ _ hj_mem]
            have hrest : ∏ x ∈ (Finset.range r).erase j₀,
                ‖(FinWeight.twoPoint (∑ n ∈ blk r x, c n)).hat θ‖ ≤ 1 :=
              Finset.prod_le_one (fun _ _ => norm_nonneg _)
                (fun _ _ => FinWeight.norm_hat_le_one _ _)
            nlinarith [norm_nonneg ((FinWeight.twoPoint (∑ n ∈ blk r j₀, c n)).hat θ)]
          have hdist_lt : distToInt (((∑ n ∈ blk r j₀, c n : ℕ) : ℝ) * θ - 1 / 2) <
              1 / ((r : ℝ) + 1) := by
            rw [← hΘ_eq]; exact hblk_dist r j₀
          calc ‖(nu r).hat θ‖
              = ‖(nu₁ r).hat θ‖ * ‖(nu₂ r).hat θ‖ := by rw [FinWeight.hat_conv, norm_mul]
            _ ≤ 1 * ‖(FinWeight.twoPoint (∑ n ∈ blk r j₀, c n)).hat θ‖ :=
                mul_le_mul h1_le h2_le (norm_nonneg _) zero_le_one
            _ = |Real.cos (Real.pi * (((∑ n ∈ blk r j₀, c n : ℕ) : ℝ) * θ))| := by
                rw [one_mul, FinWeight.norm_hat_twoPoint]
            _ ≤ Real.pi * distToInt (((∑ n ∈ blk r j₀, c n : ℕ) : ℝ) * θ - 1 / 2) :=
                abs_cos_pi_le_pi_mul_distToInt_sub_half _
            _ ≤ Real.pi * (1 / ((r : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hdist_lt.le Real.pi_pos.le
            _ = Real.pi / ((r : ℝ) + 1) := by ring
        have hpi_zero : Tendsto (fun r : ℕ => Real.pi / ((r : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hle_ev hpi_zero
      · have hle : ∀ r, ‖(nu r).hat θ‖ ≤ ‖(nu₁ r).hat θ‖ := fun r => by
          rw [FinWeight.hat_conv, norm_mul]
          have h2_le := FinWeight.norm_hat_le_one (nu₂ r) θ
          nlinarith [norm_nonneg ((nu₁ r).hat θ)]
        exact squeeze_zero (fun _ => norm_nonneg _) hle (hbase_tendsto θ h2)
  · let nu : ℕ → FinWeight := fun r =>
      FinWeight.convRange (r + 1) (fun i => FinWeight.twoPoint (c i))
    refine ⟨nu, ?_, ?_⟩
    · intro r n hn
      exact subsetSums_mono (by rintro x ⟨i, _, rfl⟩; exact hc_mem i) (hbase_supp r n hn)
    · intro θ hθ
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdiv2 : ¬ Summable (fun n => distToInt ((c n : ℝ) * θ) ^ 2) := fun h2 =>
        hne ⟨θ, hθ, h2⟩
      exact hbase_tendsto θ hdiv2

end IrrationalKiller

/- ### Finite-Sum Parseval & Self-Contained Griesmer Lemma -/

section GriesmerLemma

@[category API, AMS 11]
private lemma integral_eChar_mul_star (m n : ℕ) :
    ∫ θ in (0 : ℝ)..1, eChar ((m : ℝ) * θ) * starRingEnd ℂ (eChar ((n : ℝ) * θ)) =
      if m = n then (1 : ℂ) else 0 := by
  have hprod : ∀ θ : ℝ,
      eChar ((m : ℝ) * θ) * starRingEnd ℂ (eChar ((n : ℝ) * θ)) =
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - (n : ℂ))) * (θ : ℂ)) := by
    intro θ
    rw [star_eChar, ← eChar_add, eChar]
    congr 1
    push_cast
    ring
  simp_rw [hprod]
  split_ifs with hmn
  · subst hmn
    simp
  · set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) - (n : ℂ))
    have hc : c ≠ 0 := by
      have hdiff : ((m : ℂ) - (n : ℂ)) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmn)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hdiff
    rw [integral_exp_mul_complex hc]
    have hexp1 : Complex.exp c = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨(m : ℤ) - (n : ℤ), by dsimp [c]; push_cast; ring⟩
    simp [hexp1]

@[category API, AMS 11]
private lemma parseval_finset (S : Finset ℕ) (a : ℕ → ℝ) :
    ∫ θ in (0 : ℝ)..1, ‖∑ n ∈ S, (a n : ℂ) * eChar ((n : ℝ) * θ)‖ ^ 2 =
      ∑ n ∈ S, (a n) ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hnorm_sq : ∀ θ : ℝ,
      ((‖∑ n ∈ S, (a n : ℂ) * eChar ((n : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S, ((a m : ℂ) * (a n : ℂ)) *
          (eChar ((m : ℝ) * θ) * starRingEnd ℂ (eChar ((n : ℝ) * θ))) := by
    intro θ
    set z : ℂ := ∑ n ∈ S, (a n : ℂ) * eChar ((n : ℝ) * θ)
    have hz : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hz]
    simp only [z, map_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    ring
  simp_rw [hnorm_sq]
  have hint : ∀ m ∈ S, IntervalIntegrable
      (fun θ : ℝ => ∑ n ∈ S, ((a m : ℂ) * (a n : ℂ)) *
        (eChar ((m : ℝ) * θ) * starRingEnd ℂ (eChar ((n : ℝ) * θ)))) volume 0 1 := by
    intro m _
    refine Continuous.intervalIntegrable ?_ 0 1
    refine continuous_finsetSum _ fun n _ => ?_
    exact continuous_const.mul ((continuous_eChar.comp (continuous_const.mul continuous_id)).mul
      (Complex.continuous_conj.comp (continuous_eChar.comp (continuous_const.mul continuous_id))))
  rw [intervalIntegral.integral_finsetSum hint]
  have hterm : ∀ m ∈ S,
      (∫ θ in (0 : ℝ)..1, ∑ n ∈ S, ((a m : ℂ) * (a n : ℂ)) *
        (eChar ((m : ℝ) * θ) * starRingEnd ℂ (eChar ((n : ℝ) * θ)))) =
      ((a m ^ 2 : ℝ) : ℂ) := by
    intro m hm
    have hint2 : ∀ n ∈ S, IntervalIntegrable
        (fun θ : ℝ => ((a m : ℂ) * (a n : ℂ)) *
          (eChar ((m : ℝ) * θ) * starRingEnd ℂ (eChar ((n : ℝ) * θ)))) volume 0 1 := by
      intro n _
      refine Continuous.intervalIntegrable ?_ 0 1
      exact continuous_const.mul ((continuous_eChar.comp (continuous_const.mul continuous_id)).mul
        (Complex.continuous_conj.comp (continuous_eChar.comp (continuous_const.mul continuous_id))))
    rw [intervalIntegral.integral_finsetSum hint2]
    have hinner : ∀ n ∈ S,
        (∫ θ in (0 : ℝ)..1, ((a m : ℂ) * (a n : ℂ)) *
          (eChar ((m : ℝ) * θ) * starRingEnd ℂ (eChar ((n : ℝ) * θ)))) =
        if m = n then ((a m : ℂ) * (a n : ℂ)) else 0 := by
      intro n _
      rw [intervalIntegral.integral_const_mul, integral_eChar_mul_star]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq S m, if_pos hm]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Complex.ofReal_sum]

@[category API, AMS 11]
private lemma integral_Icc_zero_one_eq (f : ℝ → ℝ) :
    ∫ θ in Set.Icc (0 : ℝ) 1, f θ = ∫ θ in (0 : ℝ)..1, f θ := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

/-- Self-contained Griesmer thickness lemma: if `X` is syndetic with gap `K` and `μ_r` is a
Hartman sequence supported on `Y`, then `X + Y` contains an interval `[a₀, a₀ + K]`. -/
@[category API, AMS 11]
private lemma griesmer_thick_interval
    {X Y : Set ℕ} {K : ℕ}
    (hSyn : ∀ m : ℕ, ∃ w ∈ X, m ≤ w ∧ w ≤ m + K)
    (μ : ℕ → FinWeight)
    (hμ_supp : ∀ r, ∀ n ∈ (μ r).supp, n ∈ Y)
    (hμ_zero : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun r => (μ r).hat θ) atTop (nhds 0)) :
    ∃ a₀ : ℕ, ∀ d ≤ K, ∃ x ∈ X, ∃ y ∈ Y, x + y = a₀ + d := by
  classical
  -- Step 1: Syndeticity gives positive lower density α = 1 / (2(K + 1)) for X ∩ [1, k].
  let Xk : ℕ → Finset ℕ := fun k => (Finset.Icc 1 k).filter (· ∈ X)
  let α : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hα_pos : 0 < α := by positivity
  have hcard_ge : ∀ k ≥ 2 * (K + 1), α * (k : ℝ) ≤ ((Xk k).card : ℝ) := by
    intro k hk
    set q := k / (K + 1)
    choose w hw_mem hw_ge hw_le using hSyn
    let f : Fin q → ℕ := fun i => w (1 + i.1 * (K + 1))
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 := hw_le (1 + i.1 * (K + 1))
        have h2 := hw_ge (1 + j.1 * (K + 1))
        have h3 : (i.1 + 1) * (K + 1) ≤ j.1 * (K + 1) :=
          Nat.mul_le_mul_right (K + 1) (Nat.succ_le_of_lt hlt)
        have : f i < f j := by dsimp [f]; nlinarith
        omega
      · have h1 := hw_le (1 + j.1 * (K + 1))
        have h2 := hw_ge (1 + i.1 * (K + 1))
        have h3 : (j.1 + 1) * (K + 1) ≤ i.1 * (K + 1) :=
          Nat.mul_le_mul_right (K + 1) (Nat.succ_le_of_lt hgt)
        have : f j < f i := by dsimp [f]; nlinarith
        omega
    have hf_mem : ∀ i : Fin q, f i ∈ Xk k := by
      intro i
      simp only [Xk, Finset.mem_filter, Finset.mem_Icc]
      have hge := hw_ge (1 + i.1 * (K + 1))
      have hle := hw_le (1 + i.1 * (K + 1))
      have hbound : (i.1 + 1) * (K + 1) ≤ k := by
        calc (i.1 + 1) * (K + 1)
            ≤ q * (K + 1) := Nat.mul_le_mul_right (K + 1) (Nat.succ_le_of_lt i.2)
          _ ≤ k := Nat.div_mul_le_self k (K + 1)
      have h1 : 1 + i.1 * (K + 1) + K = (i.1 + 1) * (K + 1) := by ring
      dsimp only [f]
      exact ⟨⟨by omega, by omega⟩, hw_mem _⟩
    have hq_le : q ≤ (Xk k).card := by
      calc q = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (Xk k).card := Finset.card_le_card fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            exact hf_mem i
    have hq_nat : k < (q + 1) * (K + 1) := by
      have h1 : (K + 1) * q + k % (K + 1) = k := Nat.div_add_mod k (K + 1)
      have h2 : k % (K + 1) < K + 1 := Nat.mod_lt k (Nat.succ_pos K)
      nlinarith
    have hq_real : (k : ℝ) ≤ ((q : ℝ) + 1) * ((K : ℝ) + 1) := by
      exact_mod_cast hq_nat.le
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hk_real : (2 : ℝ) * ((K : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk
    have hq_lb : α * (k : ℝ) ≤ (q : ℝ) := by
      dsimp only [α]
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      nlinarith
    exact le_trans hq_lb (by exact_mod_cast hq_le)
  -- Step 2: Build probability measures σ_k on Icc 0 1 with density |f̂_k(θ)|^2 / |Xk k|.
  let fHat : ℕ → ℝ → ℂ := fun k θ => ∑ n ∈ Xk k, eChar ((n : ℝ) * θ)
  have hfHat_cont : ∀ k, Continuous (fHat k) := fun k =>
    continuous_finsetSum _ fun n _ => continuous_eChar.comp (continuous_const.mul continuous_id)
  have hfHat_parseval : ∀ k, ∫ θ in (0 : ℝ)..1, ‖fHat k θ‖ ^ 2 = ((Xk k).card : ℝ) := by
    intro k
    have hp := parseval_finset (Xk k) (fun _ => (1 : ℝ))
    simpa [fHat] using hp
  have hfHat_lb : ∀ (k : ℕ), ∀ θ ∈ Set.Icc (0 : ℝ) (1 / (6 * (k : ℝ))),
      ((Xk k).card : ℝ) / 2 ≤ ‖fHat k θ‖ := by
    intro k θ hθ
    have hre : ((Xk k).card : ℝ) / 2 ≤ (fHat k θ).re := by
      have hsum_re : (fHat k θ).re = ∑ n ∈ Xk k, Real.cos (2 * Real.pi * ((n : ℝ) * θ)) := by
        simp only [fHat, Complex.re_sum, re_eChar]
      rw [hsum_re]
      have hterm : ∀ n ∈ Xk k, (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ((n : ℝ) * θ)) := by
        intro n hn
        simp only [Xk, Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_le : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn.1.2
        have h0 : 0 ≤ 2 * Real.pi * ((n : ℝ) * θ) :=
          mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (mul_nonneg (Nat.cast_nonneg n) hθ.1)
        have hle_pi3 : 2 * Real.pi * ((n : ℝ) * θ) ≤ Real.pi / 3 := by
          by_cases hk0 : k = 0
          · subst hk0; omega
          · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
            have h1 : (n : ℝ) * θ ≤ (k : ℝ) * (1 / (6 * (k : ℝ))) :=
              mul_le_mul hn_le hθ.2 hθ.1 hk_pos.le
            have h2 : (k : ℝ) * (1 / (6 * (k : ℝ))) = 1 / 6 := by field_simp [hk_pos.ne']
            nlinarith [Real.pi_pos]
        calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
          _ ≤ Real.cos (2 * Real.pi * ((n : ℝ) * θ)) :=
              Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hle_pi3
      calc ((Xk k).card : ℝ) / 2
          = ∑ _n ∈ Xk k, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ n ∈ Xk k, Real.cos (2 * Real.pi * ((n : ℝ) * θ)) := Finset.sum_le_sum hterm
    exact le_trans hre (Complex.re_le_norm _)
  let I01 : Set ℝ := Set.Icc (0 : ℝ) 1
  let lam0 : Measure I01 := Measure.comap Subtype.val volume
  have hlam0_univ : lam0 Set.univ = 1 := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs => MeasurableSet.subtype_image measurableSet_Icc hs) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe_subtype]
    change volume (Set.Icc (0 : ℝ) 1) = 1
    simp [Real.volume_Icc]
  have : IsFiniteMeasure lam0 := ⟨by rw [hlam0_univ]; exact ENNReal.one_lt_top⟩
  let K0 : ℕ := 2 * (K + 1)
  have hcard_pos : ∀ n : ℕ, (0 : ℝ) < ((Xk (n + K0)).card : ℝ) := fun n => by
    have h := hcard_ge (n + K0) (by omega)
    have hk_pos : (0 : ℝ) < (n + K0 : ℕ) := by positivity
    nlinarith
  let dens : ℕ → ℝ → ℝ := fun n θ => ‖fHat (n + K0) θ‖ ^ 2 / ((Xk (n + K0)).card : ℝ)
  have hdens_nonneg : ∀ n θ, 0 ≤ dens n θ := fun n θ => by
    dsimp [dens]; positivity
  have hdens_cont : ∀ n, Continuous (dens n) := fun n =>
    ((hfHat_cont (n + K0)).norm.pow 2).div_const _
  have hdens_int_one : ∀ n, ∫ θ in (0 : ℝ)..1, dens n θ = 1 := fun n => by
    dsimp only [dens]
    rw [intervalIntegral.integral_div, hfHat_parseval, div_self (hcard_pos n).ne']
  let σ_meas : ℕ → Measure I01 := fun n =>
    lam0.withDensity (fun x : I01 => ((Real.toNNReal (dens n x.1) : NNReal) : ENNReal))
  have hσ_prob : ∀ n, IsProbabilityMeasure (σ_meas n) := by
    intro n
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcoe : (fun x : I01 => ((Real.toNNReal (dens n x.1) : NNReal) : ENNReal)) =
        (fun x : I01 => ENNReal.ofReal (dens n x.1)) := by
      ext x; rfl
    rw [hcoe]
    have hint : Integrable (fun x : I01 => dens n x.1) lam0 := by
      refine Integrable.of_bound ((hdens_cont n).comp continuous_subtype_val).aestronglyMeasurable
        (((Xk (n + K0)).card : ℝ)) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hdens_nonneg n x.1)]
      have hnorm : ‖fHat (n + K0) x.1‖ ≤ ((Xk (n + K0)).card : ℝ) := by
        calc ‖fHat (n + K0) x.1‖
            ≤ ∑ m ∈ Xk (n + K0), ‖eChar ((m : ℝ) * x.1)‖ := norm_sum_le _ _
          _ = ((Xk (n + K0)).card : ℝ) := by simp [norm_eChar]
      dsimp only [dens]
      rw [div_le_iff₀ (hcard_pos n)]
      nlinarith [norm_nonneg (fHat (n + K0) x.1)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => hdens_nonneg n x.1)]
    rw [integral_subtype_comap measurableSet_Icc (dens n), integral_Icc_zero_one_eq,
      hdens_int_one n, ENNReal.ofReal_one]
  let σ_seq : ℕ → ProbabilityMeasure I01 := fun n => ⟨σ_meas n, hσ_prob n⟩
  have hσ_integral : ∀ (n : ℕ) (φ : ℝ → ℝ),
      ∫ x : I01, φ x.1 ∂(σ_seq n : Measure I01) = ∫ θ in (0 : ℝ)..1, dens n θ * φ θ := by
    intro n φ
    change ∫ x : I01, φ x.1 ∂(lam0.withDensity
      (fun x : I01 => ((Real.toNNReal (dens n x.1) : NNReal) : ENNReal))) = _
    have hmeas : Measurable (fun x : I01 => Real.toNNReal (dens n x.1)) :=
      (continuous_real_toNNReal.comp ((hdens_cont n).comp continuous_subtype_val)).measurable
    rw [integral_withDensity_eq_integral_smul hmeas]
    have hfun : (fun x : I01 => Real.toNNReal (dens n x.1) • φ x.1) =
        (fun x : I01 => dens n x.1 * φ x.1) := by
      ext x
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hdens_nonneg n x.1)]
    rw [hfun, integral_subtype_comap measurableSet_Icc (fun θ => dens n θ * φ θ),
      integral_Icc_zero_one_eq]
  -- Step 3: Extract a weakly convergent subsequence σ_{φ m} → σ.
  obtain ⟨σ, φ_sub, hφ_strict, hφ_tendsto⟩ := SeqCompactSpace.tendsto_subseq σ_seq
  have hweak : ∀ (g : ℝ → ℝ), Continuous g →
      Tendsto (fun m => ∫ x : I01, g x.1 ∂(σ_seq (φ_sub m) : Measure I01))
        atTop (nhds (∫ x : I01, g x.1 ∂(σ : Measure I01))) := by
    intro g hg
    let bg : BoundedContinuousFunction I01 ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x : I01 => g x.1, hg.comp continuous_subtype_val⟩
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_tendsto) bg
  -- Step 4: Uniform lower bound ∫ |μ̂_r|^2 dσ ≥ α / 48.
  have hlb_σ : ∀ r : ℕ, α / 48 ≤ ∫ x : I01, ‖(μ r).hat x.1‖ ^ 2 ∂(σ : Measure I01) := by
    intro r
    have hcont_r : Continuous (fun θ : ℝ => ‖(μ r).hat θ‖ ^ 2) :=
      ((μ r).continuous_hat.norm).pow 2
    have hval0 : ‖(μ r).hat 0‖ ^ 2 = 1 := by simp [FinWeight.hat_zero]
    have hcont0 : ContinuousAt (fun θ : ℝ => ‖(μ r).hat θ‖ ^ 2) 0 := hcont_r.continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 (1 / 2) (by norm_num)
    set η : ℝ := min (δ / 2) 1
    have hη_pos : 0 < η := lt_min (by linarith) zero_lt_one
    have hη_le1 : η ≤ 1 := min_le_right _ _
    have hμ_ge : ∀ θ ∈ Set.Icc (0 : ℝ) η, (1 / 2 : ℝ) ≤ ‖(μ r).hat θ‖ ^ 2 := by
      intro θ hθ
      have hdist : dist θ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
        linarith [hθ.2, min_le_left (δ / 2) 1]
      have h := hδ hdist
      rw [hval0, Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    have hev_lb : ∀ᶠ m in atTop,
        α / 48 ≤ ∫ x : I01, ‖(μ r).hat x.1‖ ^ 2 ∂(σ_seq (φ_sub m) : Measure I01) := by
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / (6 * η))
      filter_upwards [Filter.eventually_ge_atTop M₀] with m hm
      rw [hσ_integral (φ_sub m) (fun θ => ‖(μ r).hat θ‖ ^ 2)]
      set n := φ_sub m
      set k := n + K0
      have hk_ge_K0 : 2 * (K + 1) ≤ k := by omega
      have hm_le_n : m ≤ n := hφ_strict.id_le m
      have hk_gt : 1 / (6 * η) < (k : ℝ) := by
        have : (M₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show M₀ ≤ k by omega)
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      set b : ℝ := 1 / (6 * (k : ℝ))
      have hb_pos : 0 < b := by positivity
      have hb_le_η : b ≤ η := by
        dsimp only [b]
        rw [div_le_iff₀ (by positivity)]
        have h1 : 1 < 6 * η * (k : ℝ) := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * η)).mp hk_gt
          linarith
        linarith
      have hb_le_1 : b ≤ 1 := le_trans hb_le_η hη_le1
      have hsplit : (∫ θ in (0 : ℝ)..1, dens n θ * ‖(μ r).hat θ‖ ^ 2) =
          (∫ θ in (0 : ℝ)..b, dens n θ * ‖(μ r).hat θ‖ ^ 2) +
          (∫ θ in b..1, dens n θ * ‖(μ r).hat θ‖ ^ 2) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (((hdens_cont n).mul hcont_r).intervalIntegrable 0 b)
          (((hdens_cont n).mul hcont_r).intervalIntegrable b 1)).symm
      have htail_nonneg : 0 ≤ ∫ θ in b..1, dens n θ * ‖(μ r).hat θ‖ ^ 2 :=
        intervalIntegral.integral_nonneg hb_le_1 fun θ _ =>
          mul_nonneg (hdens_nonneg n θ) (sq_nonneg _)
      have hhead_ge : ∫ θ in (0 : ℝ)..b, (((Xk k).card : ℝ) / 8) ≤
          ∫ θ in (0 : ℝ)..b, dens n θ * ‖(μ r).hat θ‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on hb_pos.le
          (continuous_const.intervalIntegrable 0 b)
          (((hdens_cont n).mul hcont_r).intervalIntegrable 0 b) fun θ hθ => ?_
        have hf_ge : ((Xk k).card : ℝ) / 2 ≤ ‖fHat k θ‖ := hfHat_lb k θ hθ
        have hf_sq : ((Xk k).card : ℝ) ^ 2 / 4 ≤ ‖fHat k θ‖ ^ 2 := by
          have hc0 : (0 : ℝ) ≤ ((Xk k).card : ℝ) / 2 := by positivity
          nlinarith
        have hdens_ge : ((Xk k).card : ℝ) / 4 ≤ dens n θ := by
          dsimp only [dens]
          rw [le_div_iff₀ (hcard_pos n)]
          nlinarith
        have hμ_ge' : (1 / 2 : ℝ) ≤ ‖(μ r).hat θ‖ ^ 2 :=
          hμ_ge θ ⟨hθ.1, le_trans hθ.2 hb_le_η⟩
        nlinarith [hdens_nonneg n θ]
      have hconst_int : ∫ _θ in (0 : ℝ)..b, (((Xk k).card : ℝ) / 8) =
          b * (((Xk k).card : ℝ) / 8) := by
        simp [intervalIntegral.integral_const]
        ring
      have hfinal : α / 48 ≤ b * (((Xk k).card : ℝ) / 8) := by
        have hck := hcard_ge k hk_ge_K0
        have hb_eq : b * (α * (k : ℝ) / 8) = α / 48 := by
          dsimp only [b]
          field_simp [hk_pos.ne']
          ring
        nlinarith [hb_pos]
      linarith
    exact ge_of_tendsto (hweak _ hcont_r) hev_lb
  -- Step 5: Dominated Convergence on σ for F_r(θ) = ∑_{j=1}^K |e(jθ) - 1|^2 |μ̂_r(θ)|^2.
  let F : ℕ → ℝ → ℝ := fun r θ =>
    ∑ j ∈ Finset.Icc 1 K, ‖eChar ((j : ℝ) * θ) - 1‖ ^ 2 * ‖(μ r).hat θ‖ ^ 2
  have hF_cont : ∀ r, Continuous (F r) := fun r => by
    refine continuous_finsetSum _ fun j _ => ?_
    exact (((continuous_eChar.comp (continuous_const.mul continuous_id)).sub
      continuous_const).norm.pow 2).mul (((μ r).continuous_hat.norm).pow 2)
  have hF_tendsto_zero : Tendsto (fun r => ∫ x : I01, F r x.1 ∂(σ : Measure I01))
      atTop (nhds 0) := by
    have hzero_int : (0 : ℝ) = ∫ _x : I01, (0 : ℝ) ∂(σ : Measure I01) := by simp
    rw [hzero_int]
    refine tendsto_integral_of_dominated_convergence (fun _ : I01 => (4 * (K : ℝ))) ?_ ?_ ?_ ?_
    · intro r
      exact ((hF_cont r).comp continuous_subtype_val).aestronglyMeasurable
    · exact integrable_const _
    · intro r
      refine Eventually.of_forall fun x => ?_
      have hnonneg : 0 ≤ F r x.1 := Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      calc F r x.1
          ≤ ∑ _j ∈ Finset.Icc 1 K, (4 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 : ‖eChar ((j : ℝ) * x.1) - 1‖ ≤ 2 := by
              calc ‖eChar ((j : ℝ) * x.1) - 1‖
                  ≤ ‖eChar ((j : ℝ) * x.1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ = 2 := by rw [norm_eChar, norm_one]; norm_num
            have h2 : ‖eChar ((j : ℝ) * x.1) - 1‖ ^ 2 ≤ 4 := by
              nlinarith [norm_nonneg (eChar ((j : ℝ) * x.1) - 1)]
            have h3 : ‖(μ r).hat x.1‖ ^ 2 ≤ 1 := by
              have := (μ r).norm_hat_le_one x.1
              nlinarith [norm_nonneg ((μ r).hat x.1)]
            nlinarith [sq_nonneg ‖eChar ((j : ℝ) * x.1) - 1‖, sq_nonneg ‖(μ r).hat x.1‖]
        _ = 4 * (K : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [mul_comm]
    · refine Eventually.of_forall fun x => ?_
      rcases eq_or_lt_of_le x.2.1 with hx0 | hx0
      · have hFx : ∀ r, F r x.1 = 0 := fun r => by
          dsimp only [F]
          apply Finset.sum_eq_zero; intro j _
          rw [← hx0, mul_zero, eChar_zero, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul]
        simp_rw [hFx]
        exact tendsto_const_nhds
      · rcases eq_or_lt_of_le x.2.2 with hx1 | hx1
        · have hFx : ∀ r, F r x.1 = 0 := fun r => by
            dsimp only [F]
            apply Finset.sum_eq_zero; intro j _
            rw [hx1, mul_one, eChar_nat, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul]
          simp_rw [hFx]
          exact tendsto_const_nhds
        · have hμ_sq : Tendsto (fun r => ‖(μ r).hat x.1‖ ^ 2) atTop (nhds 0) := by
            have hnorm := (tendsto_zero_iff_norm_tendsto_zero.mp (hμ_zero x.1 ⟨hx0, hx1⟩))
            simpa using hnorm.pow 2
          have hsum0 : Tendsto (fun r => F r x.1) atTop
              (nhds (∑ _j ∈ Finset.Icc 1 K, (0 : ℝ))) := by
            refine tendsto_finsetSum _ fun j _ => ?_
            simpa using hμ_sq.const_mul (‖eChar ((j : ℝ) * x.1) - 1‖ ^ 2)
          simpa using hsum0
  -- Step 6: Choose r and m so that ∫ F_r dσ_{k_m} < ∫ |μ̂_r|^2 dσ_{k_m}.
  have hex_r : ∃ r, ∫ x : I01, F r x.1 ∂(σ : Measure I01) < α / 48 := by
    have hev := hF_tendsto_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < α / 48))
    exact hev.exists
  rcases hex_r with ⟨r, hr⟩
  have hlt_σ : ∫ x : I01, (F r x.1 - ‖(μ r).hat x.1‖ ^ 2) ∂(σ : Measure I01) < 0 := by
    have hcont1 : Continuous (fun x : I01 => F r x.1) := (hF_cont r).comp continuous_subtype_val
    have hcont2 : Continuous (fun x : I01 => ‖(μ r).hat x.1‖ ^ 2) :=
      (((μ r).continuous_hat.norm).pow 2).comp continuous_subtype_val
    have hi1 : Integrable (fun x : I01 => F r x.1) (σ : Measure I01) :=
      hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x : I01 => ‖(μ r).hat x.1‖ ^ 2) (σ : Measure I01) :=
      hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi1 hi2]
    linarith [hlb_σ r]
  have hweak_diff := hweak (fun θ => F r θ - ‖(μ r).hat θ‖ ^ 2)
    ((hF_cont r).sub (((μ r).continuous_hat.norm).pow 2))
  obtain ⟨m, hm⟩ := (hweak_diff.eventually (gt_mem_nhds hlt_σ)).exists
  -- Step 7: Multiply by |Xk k| and apply Parseval to h = 1_{Xk k} * μ_r.
  set n := φ_sub m
  set k := n + K0
  rw [hσ_integral n (fun θ => F r θ - ‖(μ r).hat θ‖ ^ 2)] at hm
  have hmul_lt : ∫ θ in (0 : ℝ)..1,
      (‖fHat k θ‖ ^ 2 * F r θ - ‖fHat k θ‖ ^ 2 * ‖(μ r).hat θ‖ ^ 2) < 0 := by
    have hrew : ∀ θ : ℝ,
        ((Xk k).card : ℝ) * (dens n θ * (F r θ - ‖(μ r).hat θ‖ ^ 2)) =
          ‖fHat k θ‖ ^ 2 * F r θ - ‖fHat k θ‖ ^ 2 * ‖(μ r).hat θ‖ ^ 2 := by
      intro θ
      dsimp only [dens]
      have hcne := (hcard_pos n).ne'
      field_simp [hcne]
      ring
    have hscaled : ((Xk k).card : ℝ) *
        ∫ θ in (0 : ℝ)..1, dens n θ * (F r θ - ‖(μ r).hat θ‖ ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (hcard_pos n) hm
    rw [← intervalIntegral.integral_const_mul] at hscaled
    simpa only [hrew] using hscaled
  let S : Finset ℕ := (Xk k ×ˢ (μ r).supp).image (fun p => p.1 + p.2)
  let h : ℕ → ℝ := fun z =>
    ∑ p ∈ Xk k ×ˢ (μ r).supp, if z = p.1 + p.2 then (μ r).w p.2 else 0
  have hh_nonneg : ∀ z, 0 ≤ h z := fun z =>
    Finset.sum_nonneg fun p _ => by split_ifs <;> [exact (μ r).nonneg _; exact le_rfl]
  have hh_zero : ∀ z ∉ S, h z = 0 := fun z hz => by
    apply Finset.sum_eq_zero
    intro p hp
    have hne : z ≠ p.1 + p.2 := fun heq => hz (Finset.mem_image.mpr ⟨p, hp, heq.symm⟩)
    simp [hne]
  have hh_hat : ∀ θ : ℝ, ∑ z ∈ S, (h z : ℂ) * eChar ((z : ℝ) * θ) = fHat k θ * (μ r).hat θ := by
    intro θ
    simp only [h, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ p ∈ Xk k ×ˢ (μ r).supp,
        (∑ z ∈ S, ((if z = p.1 + p.2 then (μ r).w p.2 else 0 : ℝ) : ℂ) * eChar ((z : ℝ) * θ)) =
          eChar ((p.1 : ℝ) * θ) * (((μ r).w p.2 : ℂ) * eChar ((p.2 : ℝ) * θ)) := by
      intro p hp
      have hrew : ∀ z : ℕ,
          ((if z = p.1 + p.2 then (μ r).w p.2 else 0 : ℝ) : ℂ) * eChar ((z : ℝ) * θ) =
          if z = p.1 + p.2 then ((μ r).w p.2 : ℂ) * eChar (((p.1 + p.2 : ℕ) : ℝ) * θ) else 0 := by
        intro z; split_ifs with hz <;> simp [hz]
      have hmem : p.1 + p.2 ∈ S := Finset.mem_image.mpr ⟨p, hp, rfl⟩
      simp_rw [hrew]
      rw [Finset.sum_ite_eq', if_pos hmem]
      push_cast
      rw [add_mul, eChar_add]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    rfl
  let T : Finset ℕ := Finset.range (S.sup id + K + 1)
  have hS_sub_T : S ⊆ T := fun z hz =>
    Finset.mem_range.mpr (by have : z ≤ S.sup id := Finset.le_sup (f := id) hz; omega)
  have hparseval_h : ∫ θ in (0 : ℝ)..1, ‖fHat k θ‖ ^ 2 * ‖(μ r).hat θ‖ ^ 2 =
      ∑ z ∈ T, (h z) ^ 2 := by
    have heq_int : ∀ θ : ℝ, ‖fHat k θ‖ ^ 2 * ‖(μ r).hat θ‖ ^ 2 =
        ‖∑ z ∈ T, (h z : ℂ) * eChar ((z : ℝ) * θ)‖ ^ 2 := by
      intro θ
      rw [← mul_pow, ← norm_mul, ← hh_hat θ]
      congr 2
      exact Finset.sum_subset hS_sub_T fun z _ hz => by simp [hh_zero z hz]
    simp_rw [heq_int]
    exact parseval_finset T h
  have hparseval_shift : ∀ j ∈ Finset.Icc 1 K,
      ∫ θ in (0 : ℝ)..1, ‖fHat k θ‖ ^ 2 * (‖eChar ((j : ℝ) * θ) - 1‖ ^ 2 * ‖(μ r).hat θ‖ ^ 2) =
        ∑ z ∈ T, ((if j ≤ z then h (z - j) else 0) - h z) ^ 2 := by
    intro j hj
    have hj_le_K : j ≤ K := (Finset.mem_Icc.mp hj).2
    let g : ℕ → ℝ := fun z => (if j ≤ z then h (z - j) else 0) - h z
    have hg_hat : ∀ θ : ℝ, ∑ z ∈ T, (g z : ℂ) * eChar ((z : ℝ) * θ) =
        (eChar ((j : ℝ) * θ) - 1) * (fHat k θ * (μ r).hat θ) := by
      intro θ
      simp only [g, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      have hterm2 : ∑ z ∈ T, (h z : ℂ) * eChar ((z : ℝ) * θ) = fHat k θ * (μ r).hat θ := by
        rw [← hh_hat θ]
        exact (Finset.sum_subset hS_sub_T fun z _ hz => by simp [hh_zero z hz]).symm
      have hterm1 : ∑ z ∈ T, ((if j ≤ z then h (z - j) else 0 : ℝ) : ℂ) * eChar ((z : ℝ) * θ) =
          eChar ((j : ℝ) * θ) * (fHat k θ * (μ r).hat θ) := by
        have hSimg_sub_T : S.image (· + j) ⊆ T := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
          exact Finset.mem_range.mpr (by have : a ≤ S.sup id := Finset.le_sup (f := id) ha; omega)
        have hzero_out : ∀ z ∈ T, z ∉ S.image (· + j) →
            ((if j ≤ z then h (z - j) else 0 : ℝ) : ℂ) * eChar ((z : ℝ) * θ) = 0 := by
          intro z _ hz
          split_ifs with hle
          · have hnotS : z - j ∉ S := fun hs =>
              hz (Finset.mem_image.mpr ⟨z - j, hs, Nat.sub_add_cancel hle⟩)
            simp [hh_zero _ hnotS]
          · simp
        rw [← Finset.sum_subset hSimg_sub_T hzero_out]
        rw [Finset.sum_image (fun a _ b _ hab => by omega)]
        rw [← hh_hat θ, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        have hle : j ≤ a + j := Nat.le_add_left j a
        rw [if_pos hle, Nat.add_sub_cancel]
        push_cast
        rw [add_mul, eChar_add]
        ring
      rw [hterm1, hterm2]
      ring
    have heq_int : ∀ θ : ℝ,
        ‖fHat k θ‖ ^ 2 * (‖eChar ((j : ℝ) * θ) - 1‖ ^ 2 * ‖(μ r).hat θ‖ ^ 2) =
          ‖∑ z ∈ T, (g z : ℂ) * eChar ((z : ℝ) * θ)‖ ^ 2 := by
      intro θ
      rw [hg_hat θ, norm_mul, norm_mul, mul_pow, mul_pow]
      ring
    simp_rw [heq_int]
    exact parseval_finset T g
  have hsum_lt :
      ∑ z ∈ T, (∑ j ∈ Finset.Icc 1 K, ((if j ≤ z then h (z - j) else 0) - h z) ^ 2) <
        ∑ z ∈ T, (h z) ^ 2 := by
    rw [Finset.sum_comm]
    have hlhs : ∑ j ∈ Finset.Icc 1 K, ∑ z ∈ T, ((if j ≤ z then h (z - j) else 0) - h z) ^ 2 =
        ∫ θ in (0 : ℝ)..1, ‖fHat k θ‖ ^ 2 * F r θ := by
      rw [Finset.sum_congr rfl fun j hj => (hparseval_shift j hj).symm]
      have hint_j : ∀ j ∈ Finset.Icc 1 K, IntervalIntegrable
          (fun θ : ℝ => ‖fHat k θ‖ ^ 2 * (‖eChar ((j : ℝ) * θ) - 1‖ ^ 2 * ‖(μ r).hat θ‖ ^ 2))
          volume 0 1 := by
        intro j _
        refine Continuous.intervalIntegrable ?_ 0 1
        exact ((hfHat_cont k).norm.pow 2).mul
          ((((continuous_eChar.comp (continuous_const.mul continuous_id)).sub
            continuous_const).norm.pow 2).mul (((μ r).continuous_hat.norm).pow 2))
      rw [← intervalIntegral.integral_finsetSum hint_j]
      congr 1; ext θ
      dsimp only [F]
      rw [Finset.mul_sum]
    rw [hlhs, ← hparseval_h]
    have hintA : IntervalIntegrable (fun θ : ℝ => ‖fHat k θ‖ ^ 2 * F r θ) volume 0 1 :=
      (((hfHat_cont k).norm.pow 2).mul (hF_cont r)).intervalIntegrable 0 1
    have hintB : IntervalIntegrable (fun θ : ℝ => ‖fHat k θ‖ ^ 2 * ‖(μ r).hat θ‖ ^ 2) volume 0 1 :=
      (((hfHat_cont k).norm.pow 2).mul (((μ r).continuous_hat.norm).pow 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hintA hintB] at hmul_lt
    linarith
  obtain ⟨z₀, _, hz₀⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 K, ((if j ≤ z₀ then h (z₀ - j) else 0) - h z₀) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz₀_pos : 0 < h z₀ := by
    have hsq : 0 < (h z₀) ^ 2 := lt_of_le_of_lt hsum_nonneg hz₀
    nlinarith [hh_nonneg z₀]
  have hshift_pos : ∀ j ∈ Finset.Icc 1 K, j ≤ z₀ ∧ 0 < h (z₀ - j) := by
    intro j hj
    have hterm_le : ((if j ≤ z₀ then h (z₀ - j) else 0) - h z₀) ^ 2 ≤
        ∑ i ∈ Finset.Icc 1 K, ((if i ≤ z₀ then h (z₀ - i) else 0) - h z₀) ^ 2 :=
      Finset.single_le_sum (f := fun i => ((if i ≤ z₀ then h (z₀ - i) else 0) - h z₀) ^ 2)
        (fun _ _ => sq_nonneg _) hj
    have hlt_sq : ((if j ≤ z₀ then h (z₀ - j) else 0) - h z₀) ^ 2 < (h z₀) ^ 2 :=
      lt_of_le_of_lt hterm_le hz₀
    by_cases hle : j ≤ z₀
    · rw [if_pos hle] at hlt_sq
      refine ⟨hle, ?_⟩
      nlinarith [hh_nonneg (z₀ - j)]
    · rw [if_neg hle] at hlt_sq
      nlinarith
  have hK_le : K ≤ z₀ := by
    by_cases hK0 : K = 0
    · omega
    · exact (hshift_pos K (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
  refine ⟨z₀ - K, fun d hd => ?_⟩
  have hpos_d : 0 < h (z₀ - K + d) := by
    by_cases hdK : d = K
    · subst hdK
      rwa [Nat.sub_add_cancel hK_le]
    · have hj_mem : K - d ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq : z₀ - K + d = z₀ - (K - d) := by omega
      rw [heq]
      exact (hshift_pos (K - d) hj_mem).2
  have hmem_S : z₀ - K + d ∈ S := by
    by_contra hnot
    linarith [hh_zero _ hnot]
  simp only [S, Finset.mem_image, Finset.mem_product] at hmem_S
  rcases hmem_S with ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
  exact ⟨x, (Finset.mem_filter.mp hx).2, y, hμ_supp r y hy, hxy⟩

end GriesmerLemma

/- ### Main Exported Contradiction Theorem -/

/-- Part B of the disproof of Erdős Problem 876 (Part i): no subset-sum-free set `B` admits a
good 5-part partition `(U, B₁, B₂, R, C_irr)` with modular covering on `U`, syndeticity on `B₁`
and `B₂`, countable `H₂(C_irr)`, and `L¹`-divergence on `C_irr` at all irrationals. -/
@[category API, AMS 11]
theorem contradiction_of_good_partition
    {B U B₁ B₂ R C_irr : Set ℕ} {K : ℕ}
    (hSSF : IsSubsetSumFree B)
    (hU : U ⊆ B) (hB₁ : B₁ ⊆ B) (hB₂ : B₂ ⊆ B) (hR : R ⊆ B) (hC : C_irr ⊆ B)
    (hdUB₁ : Disjoint U B₁) (hdUB₂ : Disjoint U B₂) (hdUR : Disjoint U R) (hdUC : Disjoint U C_irr)
    (hdB₁B₂ : Disjoint B₁ B₂) (hdB₁R : Disjoint B₁ R) (hdB₁C : Disjoint B₁ C_irr)
    (hdB₂R : Disjoint B₂ R) (hdB₂C : Disjoint B₂ C_irr) (hdRC : Disjoint R C_irr)
    (hRinf : R.Infinite)
    (hCinf : C_irr.Infinite)
    (hMod : ∀ M ≥ 1, ∀ r : ℕ, ∃ s ∈ subsetSums U, s ≡ r [MOD M])
    (hSyn₁ : ∀ m : ℕ, ∃ w ∈ subsetSums B₁, m ≤ w ∧ w ≤ m + K)
    (hSyn₂ : ∀ m : ℕ, ∃ w ∈ subsetSums B₂, m ≤ w ∧ w ≤ m + K)
    (hCount : ({θ : ℝ | Summable (fun c : C_irr => distToInt ((c : ℕ) * θ) ^ 2)}).Countable)
    (hIrr : ∀ θ : ℝ, Irrational θ → ¬ Summable (fun c : C_irr => distToInt ((c : ℕ) * θ))) :
    False := by
  obtain ⟨lam, hlam_supp, hlam_rat⟩ := exists_rational_killer hMod
  obtain ⟨nu, hnu_supp, hnu_irr⟩ := exists_irrational_killer hCinf hCount hIrr
  let μ : ℕ → FinWeight := fun r => (lam r).conv (nu r)
  have hμ_supp : ∀ r, ∀ n ∈ (μ r).supp, n ∈ subsetSums (U ∪ C_irr) := by
    intro r n hn
    simp only [μ, FinWeight.conv, Finset.mem_image, Finset.mem_product] at hn
    rcases hn with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact subsetSums_add_mem hdUC (hlam_supp r u hu) (hnu_supp r v hv)
  have hμ_zero : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun r => (μ r).hat θ) atTop (nhds 0) := by
    intro θ hθ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    by_cases hirr : Irrational θ
    · have hle : ∀ r, ‖(μ r).hat θ‖ ≤ ‖(nu r).hat θ‖ := fun r => by
        rw [FinWeight.hat_conv, norm_mul]
        have h1 := (lam r).norm_hat_le_one θ
        nlinarith [norm_nonneg ((nu r).hat θ)]
      exact squeeze_zero (fun _ => norm_nonneg _) hle
        (tendsto_zero_iff_norm_tendsto_zero.mp (hnu_irr θ hirr))
    · have hle : ∀ r, ‖(μ r).hat θ‖ ≤ ‖(lam r).hat θ‖ := fun r => by
        rw [FinWeight.hat_conv, norm_mul]
        have h2 := (nu r).norm_hat_le_one θ
        nlinarith [norm_nonneg ((lam r).hat θ)]
      exact squeeze_zero (fun _ => norm_nonneg _) hle
        (tendsto_zero_iff_norm_tendsto_zero.mp (hlam_rat θ hθ hirr))
  obtain ⟨a₀, ha₀⟩ := griesmer_thick_interval hSyn₁ μ hμ_supp hμ_zero
  obtain ⟨r, hr_mem, hr_gt⟩ := hRinf.exists_gt (a₀ + K)
  obtain ⟨w, hw_mem, hw_ge, hw_le⟩ := hSyn₂ (r - a₀ - K)
  have hd_le : r - w - a₀ ≤ K := by omega
  obtain ⟨x, hx_mem, y, hy_mem, hxy⟩ := ha₀ (r - w - a₀) hd_le
  have hdisj1 : Disjoint B₁ (U ∪ C_irr) := Disjoint.union_right hdUB₁.symm hdB₁C
  have hxy_mem : a₀ + (r - w - a₀) ∈ subsetSums (B₁ ∪ (U ∪ C_irr)) := by
    rw [← hxy]
    exact subsetSums_add_mem hdisj1 hx_mem hy_mem
  have hdisj2 : Disjoint (B₁ ∪ (U ∪ C_irr)) B₂ :=
    Disjoint.union_left hdB₁B₂ (Disjoint.union_left hdUB₂ hdB₂C.symm)
  have hr_eq : (a₀ + (r - w - a₀)) + w = r := by omega
  have hr_sum : r ∈ subsetSums ((B₁ ∪ (U ∪ C_irr)) ∪ B₂) := by
    rw [← hr_eq]
    exact subsetSums_add_mem hdisj2 hxy_mem hw_mem
  have hsubB : (B₁ ∪ (U ∪ C_irr)) ∪ B₂ ⊆ B :=
    Set.union_subset (Set.union_subset hB₁ (Set.union_subset hU hC)) hB₂
  have hdisjR : Disjoint ((B₁ ∪ (U ∪ C_irr)) ∪ B₂) R :=
    Disjoint.union_left (Disjoint.union_left hdB₁R (Disjoint.union_left hdUR hdRC.symm)) hdB₂R
  rcases hr_sum with ⟨F, hF_sub, hF_sum⟩
  have hF_Iio : (F : Set ℕ) ⊆ B ∩ Set.Iio r := by
    intro z hz
    have hz_all : z ∈ (B₁ ∪ (U ∪ C_irr)) ∪ B₂ := hF_sub hz
    have hz_B : z ∈ B := hsubB hz_all
    have hz_ne : z ≠ r := fun h => by
      subst h
      exact Set.disjoint_left.mp hdisjR hz_all hr_mem
    have hz_le : z ≤ r := by
      rw [hF_sum]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hz
    exact ⟨hz_B, lt_of_le_of_ne hz_le hz_ne⟩
  exact (hSSF r (hR hr_mem)).2 ⟨F, hF_Iio, hF_sum⟩

end Erdos876PartB

end Disproof

/--
Let $A=\{a_1<a_2<\cdots\}\subset \mathbb{N}$ be an infinite sum-free set - that is, there are no
solutions to
$$a=b_1+\cdots+b_r$$
with $b_1<\cdots<b_r<a\in A$. How small can $a_{n+1}-a_n$ be? Is it possible that
$a_{n+1}-a_n<n$?

The gap question is discussed by Erdős in [Er98]. We state the second question. The inequality
$a_{n+1}-a_n<n$ is required for all large $n$, because it fails for $n=1$. The first question is
vaguer and is not formalised.
-/
@[category research solved, question, AMS 11]
theorem erdos_876.parts.i :
    ¬ ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧ ∀ᶠ n : ℕ in atTop, gap A n < n := by
  rintro ⟨A, hAinf, hSSF, hGap⟩
  obtain ⟨B, U, B₁, B₂, R, C_irr, K,
    hBSSF, hU, hB₁, hB₂, hR, hC,
    hdUB₁, hdUB₂, hdUR, hdUC,
    hdB₁B₂, hdB₁R, hdB₁C,
    hdB₂R, hdB₂C, hdRC,
    hRinf, hCinf,
    hMod, hSyn₁, hSyn₂,
    hCount, hIrr⟩ := Disproof.Erdos876PartA.exists_good_partition hAinf hSSF hGap
  exact Disproof.Erdos876PartB.contradiction_of_good_partition
    hBSSF hU hB₁ hB₂ hR hC
    hdUB₁ hdUB₂ hdUR hdUC
    hdB₁B₂ hdB₁R hdB₁C
    hdB₂R hdB₂C hdRC
    hRinf hCinf
    hMod hSyn₁ hSyn₂
    hCount hIrr

def erdos_876.parts.ii.answer : ℝ := sorry

/--
In [Er75b] and [Er77c] Erdős asks to determine the maximum possible value of
$\sum_{n\in A}\frac{1}{n}$. Erdős had proved this is $<100$, and Sullivan had shown that this is
$<4$, and Sullivan conjectured the maximum is slightly larger than $2$ [Er77c, p. 52].

Here $A$ ranges over infinite sum-free sets, and the maximum is read as the supremum
`maxRecipSum`.
-/
@[category research open, question value, AMS 11]
theorem erdos_876.parts.ii : maxRecipSum = erdos_876.parts.ii.answer := by
  sorry

/--
Erdős [Er62c, Theorem I] proved that a sum-free set has density zero (restated as
[DEM99, Theorem 1]).
-/
@[category research solved, AMS 11]
theorem erdos_876.variants.density_zero (A : Set ℕ) (hA : A.Infinite) (hs : IsSubsetSumFree A) :
    A.HasDensity 0 := by
  sorry

/--
Erdős [Er62c, Theorem II] proved that $\sum_{a\in A}1/a$ converges and is $<103$ for every
infinite sum-free set $A$; see also [Er75b, p. 302] and [DEM99, p. 49]. The later paper
[Er77c, p. 52] states the bound as $100$.
-/
@[category research solved, AMS 11]
theorem erdos_876.variants.recip_sum_lt (A : Set ℕ) (hA : A.Infinite) (hs : IsSubsetSumFree A) :
    ∃ s : ℝ, s < 103 ∧ HasSum (fun a : A ↦ (1 : ℝ) / (a : ℕ)) s := by
  sorry

/--
Let $R$ be the supremum of $\sum_j 1/n_j$ over sum-free sequences $\{n_j\}$. Levine and O'Sullivan
[LeOS77] proved $R<4$ (and $R>2.035$), and Abbott [Ab87] improved the lower bound to $R>2.064$,
as reported in [DEM99, p. 50].
-/
@[category research solved, AMS 11]
theorem erdos_876.variants.recip_sum_bounds : 2.064 < maxRecipSum ∧ maxRecipSum < 4 := by
  sorry

/--
Deshouillers, Erdős and Melfi [DEM99, Theorem 3] constructed an infinite sum-free set with
$a_{n+1}/a_n\to 1$.
-/
@[category research solved, AMS 11]
theorem erdos_876.variants.dem_ratio :
    ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
      Tendsto (fun k : ℕ ↦ (Nat.nth (· ∈ A) (k + 1) : ℝ) / (Nat.nth (· ∈ A) k : ℝ))
        atTop (nhds 1) := by
  sorry

/--
Deshouillers, Erdős and Melfi [DEM99, Theorem 4] proved that for every $\delta>0$ there is an
infinite sum-free set with $a_n\sim n^{3+\delta}$; we state the consequence $a_n\ll n^{3+\delta}$.
The site writes $a_n\sim n^{3+o(1)}$.
-/
@[category research solved, AMS 11]
theorem erdos_876.variants.dem_polynomial (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧
      ∃ C : ℝ, ∀ k : ℕ, (Nat.nth (· ∈ A) k : ℝ) ≤ C * ((k : ℝ) + 1) ^ (3 + δ) := by
  sorry

end Erdos876
