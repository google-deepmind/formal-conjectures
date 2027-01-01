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

public import FormalConjecturesUtil

/-!
# The length of an $s$-increasing sequence of $r$-tuples

This file contains the formalisation of [GoLo21] up to and
including Conjecture 1.8.

*References:*
- [arxiv/1609.08688](https://arxiv.org/abs/1609.08688)
  **The length of an $s$-increasing sequence of $r$-tuples** by *W. T. Gowers, J. Long*
- [GoLo21](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/length-of-an-sincreasing-sequence-of-rtuples/7301418D47DB1ECD6BE71C20E8A98D0A)
  **The length of an $s$-increasing sequence of $r$-tuples**
  by *W. T. Gowers, J. Long*, Combinatorics, Probability and Computing (2021), 686-721
-/

@[expose] public section

namespace Arxiv.«1609.08688»

/--
Let $a = (a_1, a_2, a_3)$ and $b = (b_1, b_2, b_3)$ be two triples of integers.
Say that $a$ is $2$-less than $b$, or $a <_2 b$, if $a_i < b_i$ for at least
two coordinates $i$.
-/
def lt₂ {α : Type*} [LT α] (a b : Fin 3 → α) : Prop :=
  ∃ (i j : Fin 3), i ≠ j ∧ a i < b i ∧ a j < b j

local infix:50 " <₂ " => lt₂

@[simp, category API, AMS 5]
theorem not_lt₂ {α : Type*} [LinearOrder α] {a b : Fin 3 → α} :
    ¬a <₂ b ↔ ∀ i j, i ≠ j → a i < b i → b j ≤ a j := by simp [lt₂]

@[category API, AMS 5]
theorem not_lt₂_of_forall_le {α : Type*} [LinearOrder α] {a b : Fin 3 → α}
    (h : ∀ i, b i ≤ a i) : ¬a <₂ b := not_lt₂.2 fun _ _ _ _ => h _

@[category API, AMS 5]
theorem not_lt₂_of_exists {α : Type*} [LinearOrder α] {a b : Fin 3 → α}
    (i j : Fin 3) (hij : i ≠ j) (hi : b i ≤ a i) (hj : b j ≤ a j) :
    ¬a <₂ b := by
  refine not_lt₂.2 fun k l hkl h => ?_
  have : k ≠ i := fun hk => not_lt.2 hi (hk ▸ h)
  have : k ≠ j := fun hk => not_lt.2 hj (hk ▸ h)
  have : l = i ∨ l = j := by omega
  rcases this with (rfl | rfl); exact hi; exact hj

@[category API, AMS 5]
theorem not_lt₂_self {α : Type*} [LinearOrder α] (a : Fin 3 → α) : ¬a <₂ a := by
  simp

/-- For example, $(3, 3, 9) <_2 (5, 6, 1)$. -/
@[category test, AMS 5]
theorem lt₂_example_1 : ![3, 3, 9] <₂ ![5, 6, 1] := ⟨0, 1, zero_ne_one, by simp⟩

/-- $(5, 6, 1) <_2 (7, 7, 7)$ -/
@[category test, AMS 5]
theorem lt₂_example_2 : ![5, 6, 1] <₂ ![7, 7, 7] := ⟨0, 2, by simp, by simp⟩

/-- $(7, 7, 7) <_2 (7, 8, 9)$ -/
@[category test, AMS 5]
theorem lt₂_example_3 : ![7, 7, 7] <₂ ![7, 8, 9] := ⟨1, 2, by simp, by simp⟩

/-- but $(1, 2, 3)$ is not $2$-less than $(1, 2, 4)$. -/
@[category test, AMS 5]
theorem not_lt₂_example : ¬![1, 2, 3] <₂ ![1, 2, 4] := not_lt₂_of_exists 0 1 zero_ne_one (by simp) (by simp)

/-- The $2$-less relation is not transitive on the naturals. -/
@[category API, AMS 5]
theorem not_trans_lt₂_nat : ∃ (a b c : Fin 3 → ℕ),
    a <₂ b ∧ b <₂ c ∧ ¬a <₂ c :=
  ⟨![1, 2, 3], ![2, 3, 1], ![3, 1, 2], ⟨0, 1, zero_ne_one, by simp⟩,
     ⟨0, 2, by simp, by simp⟩, not_lt₂_of_exists 1 2 (by simp) (by simp) (by simp)⟩

/--
Since the $2$-less relation is not transitive, we make a further definition to
specify transivity.
-/
def IsIncreasing₂ {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop := s.Pairwise lt₂

@[simp, category API, AMS 5]
theorem isIncreasing₂_nil {α : Type*} [LT α] : IsIncreasing₂ (α := α) [] := by
  simp [IsIncreasing₂]

@[simp, category API, AMS 5]
theorem isIncreasing₂_singleton {α : Type*} [LT α] (a : Fin 3 → α) : IsIncreasing₂ [a] := by
  simp [IsIncreasing₂]

@[category API, AMS 5]
theorem isIncreasing₂_const_length {α : Type*} [LinearOrder α] {val : α} {s : List (Fin 3 → α)}
    (h : IsIncreasing₂ s)
    (h_const : ∀ a ∈ s, ∀ j, a j = val) : s.length < 2 := by
  by_contra!
  obtain ⟨i, j, -, hi, -⟩ :=
    List.pairwise_iff_getElem.1 h 0 1 (by linarith) (by linarith) zero_lt_one
  rw [h_const _ (List.getElem_mem _) i, h_const _ (List.getElem_mem _) i] at hi
  exact lt_irrefl _ hi

/--
Let $F(n)$ be the maximal length of a $2$-increasing sequence of triples with each coordinate
belong to $[n]$ ($= \{1, 2, ..., n\}$).
-/
noncomputable def maximalLength (n : ℕ) : ℕ :=
  sSup { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) }

local notation "F" => maximalLength

@[category test, AMS 5]
theorem maximalLength_zero : maximalLength 0 = 0 := by
  have (x : ℕ) (s : List (Fin 3 → ℕ)) :
      IsIncreasing₂ s ∧ (∀ a, a ∉ s) ∧ s.length = x ↔ s = [] ∧ x = 0 := by
    refine ⟨fun ⟨ha₁, ha₂, rfl⟩ => ?_, fun ⟨h₁, h₂⟩ => by simp [h₁, h₂]⟩
    simp only [List.length_eq_zero_iff, and_self]
    refine List.eq_nil_of_subset_nil fun ai hai => ?_
    simpa using ha₂ ai hai
  simp [maximalLength, fun x => exists_congr (this x)]

@[category test, AMS 5]
theorem maximalLength_one : maximalLength 1 = 1 := by
  classical
  have (x : ℕ) (s : List (Fin 3 → ℕ)) :
      IsIncreasing₂ s ∧ (∀ a ∈ s, ∀ i, a i = 1) ∧ s.length = x ↔
        s = [fun _ => 1] ∧ x = 1 ∨ s = [] ∧ x = 0 := by
    refine ⟨fun ⟨hs₁, hs₂, hx⟩ => ?_, fun h => by aesop⟩
    have := hx ▸ isIncreasing₂_const_length hs₁ hs₂
    interval_cases x; simp [List.length_eq_zero_iff.1 hx]; simp
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hx
    simp at hs₂
    rw [show a = fun _ => 1 from funext fun i => by simp [hs₂ i]]
  simp [maximalLength, fun x => exists_congr (this x)]
  rw [Nat.sSup_def ⟨1, by aesop⟩, Nat.find_eq_iff]
  refine ⟨by aesop, fun n hn => ?_⟩
  simp [Nat.lt_one_iff.1 hn]
  exact ⟨1, ⟨[fun _ => 1], by simp⟩, one_ne_zero⟩

/-- An 8-coloring of `{1, 2, 3, 4}³` into 2-stars around the 8 parity-subcube centers. -/
private def color4 (u : Fin 3 → ℕ) : Fin 8 :=
  let eq2 x y z :=
    (u 0 == x && u 1 == y) || (u 0 == x && u 2 == z) || (u 1 == y && u 2 == z)
  if eq2 1 1 1 then 0 else if eq2 4 4 4 then 7
  else if eq2 1 2 2 then 1 else if eq2 2 1 2 then 2 else if eq2 2 2 1 then 3
  else if eq2 3 3 4 then 4 else if eq2 3 4 3 then 5 else 6

@[category test, AMS 5]
theorem maximalLength_four : maximalLength 4 = 8 := by
  have hdec : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 4),
      color4 ![a₁.1 + 1, b₁.1 + 1, c₁.1 + 1] = color4 ![a₂.1 + 1, b₂.1 + 1, c₂.1 + 1] →
      ¬ ![a₁.1 + 1, b₁.1 + 1, c₁.1 + 1] <₂ ![a₂.1 + 1, b₂.1 + 1, c₂.1 + 1] := by
    unfold lt₂; decide +kernel
  have hub : ∀ m ∈ { List.length s |
      (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 4) (_ : IsIncreasing₂ s) }, m ≤ 8 := by
    rintro _ ⟨s, hs_range, hs_inc, rfl⟩
    have hnodup : (s.map color4).Nodup := List.pairwise_map.mpr <| hs_inc.imp_of_mem fun
      {u v} hu hv hlt hc => by
        have hu' : ∀ i, 1 ≤ u i ∧ u i ≤ 4 := fun i => Set.mem_Icc.mp (hs_range u hu ⟨i, rfl⟩)
        have hv' : ∀ i, 1 ≤ v i ∧ v i ≤ 4 := fun i => Set.mem_Icc.mp (hs_range v hv ⟨i, rfl⟩)
        have h := hdec ⟨u 0 - 1, by have := hu' 0; omega⟩ ⟨u 1 - 1, by have := hu' 1; omega⟩
          ⟨u 2 - 1, by have := hu' 2; omega⟩ ⟨v 0 - 1, by have := hv' 0; omega⟩
          ⟨v 1 - 1, by have := hv' 1; omega⟩ ⟨v 2 - 1, by have := hv' 2; omega⟩
        have hsu : ![u 0 - 1 + 1, u 1 - 1 + 1, u 2 - 1 + 1] = u := by
          ext i; fin_cases i <;> dsimp <;> [have := hu' 0; have := hu' 1; have := hu' 2] <;> omega
        have hsv : ![v 0 - 1 + 1, v 1 - 1 + 1, v 2 - 1 + 1] = v := by
          ext i; fin_cases i <;> dsimp <;> [have := hv' 0; have := hv' 1; have := hv' 2] <;> omega
        exact h (by rwa [hsu, hsv]) (by rwa [hsu, hsv])
    simpa using hnodup.length_le_card
  refine le_antisymm (csSup_le ⟨0, [], by simp, isIncreasing₂_nil, rfl⟩ hub) ?_
  refine le_csSup ⟨8, hub⟩ ⟨[![1, 1, 1], ![1, 2, 2], ![2, 1, 3], ![2, 2, 4],
      ![3, 3, 1], ![3, 4, 2], ![4, 3, 3], ![4, 4, 4]], ?_, by unfold IsIncreasing₂ lt₂; decide, rfl⟩
  intro a ha
  rw [Set.range_subset_iff]
  intro i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> simp

/-- In a set of more than $n^2$ triples with coordinates from $\{1, ..., n\}$ we must
have two triples that are equal in their first two coordinates. -/
@[category API, AMS 5]
lemma exists_pair_of_mem_Icc {s : List (Fin 3 → ℕ)} {n : ℕ} (_hn : 2 ≤ n)
    (hs₁ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (hs₂ : s.length > n ^ 2) :
    ∃ (i j : Fin s.length), i ≠ j ∧ s[i] 0 = s[j] 0 ∧ s[i] 1 = s[j] 1 := by
  classical
  let f : Fin s.length → ℕ × ℕ := fun k => (s[k] 0, s[k] 1)
  let t : Finset (ℕ × ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  have ht_card : t.card < (Finset.univ : Finset (Fin s.length)).card := by
    simp only [t, Finset.card_univ, Fintype.card_fin, Finset.card_product,
      Nat.card_Icc, Nat.add_sub_cancel, ← sq]
    exact hs₂
  have hf : ∀ k ∈ (Finset.univ : Finset (Fin s.length)), f k ∈ t := by
    intro k _
    have hmem : s[k] ∈ s := List.getElem_mem k.isLt
    have h0 := hs₁ _ hmem ⟨0, rfl⟩
    have h1 := hs₁ _ hmem ⟨1, rfl⟩
    rw [Set.mem_Icc] at h0 h1
    simp only [t, f, Finset.mem_product, Finset.mem_Icc]
    exact ⟨h0, h1⟩
  obtain ⟨i, _, j, _, hij, hfij⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to ht_card hf
  exact ⟨i, j, hij, congrArg Prod.fst hfij, congrArg Prod.snd hfij⟩

/--
For all $n$ we have $F(n) \leq n^2$.

This is the upper bound in [GoLo21, Proposition 1.4], proved by applying the
pigeonhole principle to the first two coordinates.
-/
@[category research solved, AMS 5]
theorem maximalLength_le (n : ℕ) : F n ≤ n ^ 2 := by
  by_cases hn : 2 ≤ n
  · rw [maximalLength]
    refine csSup_le ?_ ?_
    · exact ⟨0, ⟨[], by simp, isIncreasing₂_nil, rfl⟩⟩
    · intro _ hm
      rcases hm with ⟨s, hs_range, hs_inc, rfl⟩
      by_contra hle
      have hs_length : n ^ 2 < s.length := Nat.lt_of_not_ge hle
      obtain ⟨i, j, hij, h0, h1⟩ :=
        exists_pair_of_mem_Icc hn hs_range hs_length
      have hp : s.Pairwise lt₂ := hs_inc
      rcases lt_or_gt_of_ne hij with hij | hji
      · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.ge h1.ge)
          (List.pairwise_iff_get.1 hp i j hij)
      · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.le h1.le)
          (List.pairwise_iff_get.1 hp j i hji)
  · cases n with
    | zero => simp [maximalLength_zero]
    | succ n =>
      cases n with
      | zero => simp [maximalLength_one]
      | succ n =>
        exact (hn (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))).elim

/--
Whenever $n$ is a perfect square we have $F(n) \geq n^{3/2}$.

This is the lower bound in [GoLo21, Proposition 1.4]. The linked Lean proof by Wentao Li
formalizes that construction. An earlier Lean proof is in `weiyangzen/awesome_theorems`.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-13-000015"]
theorem maximalLength_ge_of_isSquare {n : ℕ} (h : IsSquare n) :
    n.sqrt ^ 3 ≤ F n := by
  sorry

/-- Two triples $t_1$ and $t_2$ are $2$-comparable if one of them is $2$-less
than the other. -/
def IsComparable₂ {α : Type*} [LT α] (t₁ t₂ : Fin 3 → α) : Prop :=
  t₁ <₂ t₂ ∨ t₂ <₂ t₁

/-- A set of triples is $2$-comparable if any two distinct members of it are $2$-comparable. -/
def IsComparableSet₂ {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop :=
  ∀ t₁ ∈ s, ∀ t₂ ∈ s, t₁ ≠ t₂ → IsComparable₂ t₁ t₂

open Filter in
/-- $F(n) \leq n^2 / \exp(\Omega(\log^*(n)))$, i.e. there is a constant $c > 0$ such that
$F(n) \leq n^2 / \exp(c \log^*(n))$ for all sufficiently large $n$. -/
@[category research solved, AMS 5]
theorem maximalLength_le_isBigO : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (F n : ℝ) ≤ (n : ℝ) ^ 2 / Real.exp (c * (Real.iteratedLog n : ℝ)) := by
  sorry

/-- We define the product of two triples $(a, b, c)$ and $(d, e, f)$ by
$((a, d), (b, e), (c, f))$, where the pairs are ordered lexicographically. -/
def tripleProduct {α : Type*} (a b : Fin 3 → α) : Fin 3 → α ×ₗ α :=
  fun i => toLex (a i, b i)

@[simp, category API, AMS 5]
theorem tripleProduct_const {α : Type*} (a : α) :
    tripleProduct (fun _ ↦ a) (fun _ ↦ a) = fun _ ↦ toLex (a, a) :=
  rfl

@[simp, category API, AMS 5]
theorem tripleProduct_vecConst_const {α : Type*} (a : α) :
    tripleProduct ![a, a, a] ![a, a, a] = ![toLex (a, a), toLex (a, a), toLex (a, a)] := by
  ext i
  fin_cases i <;> rfl

/-- We define the product $\otimes$ of two sequences $(a_i, b_i, c_i)$ and
$(d_i, e_i, f_i)$ by the sequence $((a_i, d_j), (b_i, e_j), (c_i, f_j))$, where
the indices $(i, j)$ are arranged lexicographically, and the pairs are also
ordered lexicographically. -/
def sequenceProduct {α : Type*} (s t : List (Fin 3 → α)) : List (Fin 3 → α ×ₗ α) :=
  s.flatMap (fun a => List.map (tripleProduct a) t)

local infix:100 " ⊗₂ " => sequenceProduct

@[category test, AMS 5]
theorem sequenceProduct_example :
    [![1, 1, 1]] ⊗₂ [![1, 1, 1]] = [![toLex (1, 1), toLex (1, 1), toLex (1, 1)]] := by
  simp [sequenceProduct]

/-- The product of two $2$-increasing sequences is $2$-increasing; this is the point of
ordering the pairs lexicographically. -/
@[category test, AMS 5]
theorem isIncreasing₂_sequenceProduct_example :
    IsIncreasing₂ ([![1, 1, 1], ![2, 2, 2]] ⊗₂ [![1, 1, 1], ![2, 2, 2]]) := by
  unfold IsIncreasing₂ sequenceProduct tripleProduct lt₂
  decide

/-- Suppose that for some $n$ we have $F(n) = n ^ {\alpha}$. Then there are arbitrarily
large $m$ such that $F(m) \geq m^{\alpha}$. -/
@[category research solved, AMS 5]
theorem maximalLength_pow {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e) :
    ∃ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ e ≤ F m := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Moreover, for every $\beta < \alpha$ and all sufficiently large $m$ we have
$F(m) \geq m^{\beta}$. -/
@[category research solved, AMS 5,
  formal_proof using lean4 at "https://github.com/synsis/CanonLeanBridge/blob/55b698cef228cf9a08ed854adb76b810a23a7694/proofs/Arxiv1609_08688_MaximalLengthPowEventually/Bridge_Arxiv1609_08688_MaximalLengthPowEventually.lean"]
theorem maximalLength_pow_eventually {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e)
    {b : ℝ} (hb : b < e) :
    ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ b ≤ F m := by
  sorry

/-- The strong upper bound in Conjecture 1.8 is equivalent to a natural-number inequality. -/
@[category API, AMS 5]
theorem maximalLength_le_sqrt_cube_iff (n : ℕ) :
    (F n : ℝ) ≤ Real.sqrt n ^ 3 ↔ F n ^ 2 ≤ n ^ 3 := by
  have hsq : (Real.sqrt n ^ 3)^2 = (n : ℝ)^3 := by
    rw [← pow_mul, Nat.mul_comm 3 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    (F n : ℝ) ≤ Real.sqrt n ^ 3 ↔ (F n : ℝ)^2 ≤ (Real.sqrt n ^ 3)^2 :=
      (sq_le_sq₀ (Nat.cast_nonneg (F n)) (pow_nonneg (Real.sqrt_nonneg _) _)).symm
    _ ↔ F n ^ 2 ≤ n ^ 3 := by rw [hsq]; exact_mod_cast Iff.rfl

/-- $F(n) \leq n^{3/2}$. -/
@[category research open, AMS 5]
theorem maximalLength_le_strong (n : ℕ) : F n ≤ Real.sqrt n ^ 3 := by
  sorry

end Arxiv.«1609.08688»
