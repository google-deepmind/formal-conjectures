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
# Number of minimax trees on $n$ nodes

A *minimax tree* [FH01] is a rooted binary tree, in which the left son is different from the right
son, whose nodes are labelled bijectively by a finite totally ordered set, such that the label of
every node is the minimum or the maximum of the labels in the subtree rooted at that node. We write
$a(n)$ for the number of minimax trees on $n$ nodes, and $b(n)$ for the number of ordered partitions
of an $n$-set into odd parts ([A006154](https://oeis.org/A006154)).

*References:*
- [A080795](https://oeis.org/A080795)
- [A006154](https://oeis.org/A006154)
- [FH01] D. Foata and G.-N. Han,
  [*Arbres minimax et polynômes d'André*](https://doi.org/10.1006/aama.2001.0740),
  Adv. in Appl. Math. 27 (2001), 367–389.
- [St04] R. Stephan,
  [*Prove or disprove. 100 conjectures from the OEIS*](https://arxiv.org/abs/math/0409509),
  arXiv:math/0409509 (2004).
- [PALOMAR-2026-12-07-000032](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000032&version=1)
-/

@[expose] public section

namespace OeisA80795

open Finset PowerSeries
open scoped Nat

/-- The labels of the nodes of a binary tree, from left to right. -/
def labels {α : Type*} : BinaryTree α → List α
  | .nil => []
  | .node x l r => labels l ++ x :: labels r

/-- A labelled binary tree is *minimax* if the label of every node is the minimum or the maximum of
the labels of the nodes in the subtree rooted at that node. -/
def IsMinimax {α : Type*} [LE α] : BinaryTree α → Prop
  | .nil => True
  | .node x l r =>
    ((∀ y ∈ labels (.node x l r), x ≤ y) ∨ ∀ y ∈ labels (.node x l r), y ≤ x) ∧
      IsMinimax l ∧ IsMinimax r

/-- The number of minimax trees on $n$ nodes, that is, of minimax binary trees with labels in
`Fin n`, every label being used exactly once. The left son is different from the right son. -/
noncomputable def a (n : ℕ) : ℕ :=
  {t : BinaryTree (Fin n) | (∀ i, (labels t).count i = 1) ∧ IsMinimax t}.ncard

/-! ### Enumeration of the minimax trees -/

section minimaxTrees

variable {α : Type*} [LinearOrder α]

/-- The minimax trees whose labels are the elements of `s`, each used once, for `#s ≤ k`. -/
def minimaxTrees : ℕ → Finset α → Finset (BinaryTree α)
  | 0, _ => {.nil}
  | k + 1, s =>
    if s = ∅ then {.nil} else
      {x ∈ s | (∀ y ∈ s, x ≤ y) ∨ ∀ y ∈ s, y ≤ x}.biUnion fun x ↦
        (s.erase x).powerset.biUnion fun u ↦
          image₂ (.node x) (minimaxTrees k u) (minimaxTrees k (s.erase x \ u))

@[category API, AMS 5]
theorem coe_labels_node_eq_val_iff {x : α} {l r : BinaryTree α} {s : Finset α} :
    (labels (.node x l r) : Multiset α) = s.val ↔
      x ∈ s ∧ ∃ u ⊆ s.erase x, (labels l : Multiset α) = u.val ∧
        (labels r : Multiset α) = (s.erase x \ u).val := by
  have h0 : (labels (.node x l r) : Multiset α) = x ::ₘ (↑(labels l) + ↑(labels r)) := by
    rw [labels, Multiset.coe_add, Multiset.cons_coe, Multiset.coe_eq_coe]
    exact List.perm_middle
  rw [h0]
  constructor
  · intro h
    have hx : x ∈ s := by simp [← mem_val, ← h]
    have he : (↑(labels l) + ↑(labels r) : Multiset α) = (s.erase x).val := by
      rw [erase_val, ← h, Multiset.erase_cons_head]
    have hl : (labels l : Multiset α) ≤ (s.erase x).val := he ▸ Multiset.le_add_right _ _
    have hr : (s.erase x).val - labels l = labels r := by rw [← he, add_tsub_cancel_left]
    refine ⟨hx, ⟨labels l, Multiset.nodup_of_le hl (s.erase x).nodup⟩, val_le_iff.1 hl, rfl, ?_⟩
    rw [sdiff_val]
    exact hr.symm
  · rintro ⟨hx, u, hu, hl, hr⟩
    rw [hl, hr, sdiff_val, add_tsub_cancel_of_le (val_le_iff.2 hu), erase_val,
      Multiset.cons_erase hx]

@[category API, AMS 5]
theorem mem_minimaxTrees {k : ℕ} {s : Finset α} (hs : #s ≤ k) {t : BinaryTree α} :
    t ∈ minimaxTrees k s ↔ (labels t : Multiset α) = s.val ∧ IsMinimax t := by
  induction k generalizing s t with
  | zero =>
    obtain rfl : s = ∅ := by simpa using hs
    cases t <;> simp [minimaxTrees, labels, IsMinimax]
  | succ k ih =>
    by_cases h0 : s = ∅
    · subst h0
      cases t <;> simp [minimaxTrees, labels, IsMinimax]
    cases t with
    | nil => simp [minimaxTrees, h0, labels, eq_comm (a := (0 : Multiset α))]
    | node x l r =>
      have hk : ∀ u ⊆ s.erase x, x ∈ s → #u ≤ k := fun u hu hx ↦
        Nat.le_of_lt_succ (((card_le_card hu).trans_lt (card_erase_lt_of_mem hx)).trans_le hs)
      have key : (labels (.node x l r) : Multiset α) = s.val →
          ∀ y, y ∈ labels (.node x l r) ↔ y ∈ s := fun h y ↦ by
        rw [← Multiset.mem_coe, h, mem_val]
      simp only [minimaxTrees, h0, ↓reduceIte, mem_biUnion, mem_filter, mem_powerset, mem_image₂,
        BinaryTree.node.injEq]
      constructor
      · rintro ⟨x, ⟨hx, hm⟩, u, hu, l, hl, r, hr, rfl, rfl, rfl⟩
        rw [ih (hk u hu hx)] at hl
        rw [ih (hk _ sdiff_subset hx)] at hr
        have h := coe_labels_node_eq_val_iff.2 ⟨hx, u, hu, hl.1, hr.1⟩
        exact ⟨h, by simpa only [key h] using hm, hl.2, hr.2⟩
      · rintro ⟨h, hm, hl, hr⟩
        obtain ⟨hx, u, hu, hul, hur⟩ := coe_labels_node_eq_val_iff.1 h
        exact ⟨x, ⟨hx, by simpa only [key h] using hm⟩, u, hu, l, (ih (hk u hu hx)).2 ⟨hul, hl⟩,
          r, (ih (hk _ sdiff_subset hx)).2 ⟨hur, hr⟩, rfl, rfl, rfl⟩

end minimaxTrees

/-- $a(n)$ is the cardinality of an explicit finite set. -/
@[category API, AMS 5]
theorem a_eq_card (n : ℕ) : a n = #(minimaxTrees n (univ : Finset (Fin n))) := by
  rw [a, ← Set.ncard_coe_finset]
  congr 1
  ext t
  rw [mem_coe, mem_minimaxTrees (card_fin n).le]
  exact and_congr_left fun _ ↦ by simp [Multiset.ext, Multiset.count_univ]

@[category test, AMS 5]
theorem a_0 : a 0 = 1 := by rw [a_eq_card]; decide +kernel

@[category test, AMS 5]
theorem a_1 : a 1 = 1 := by rw [a_eq_card]; decide +kernel

@[category test, AMS 5]
theorem a_2 : a 2 = 4 := by rw [a_eq_card]; decide +kernel

@[category test, AMS 5]
theorem a_3 : a 3 = 20 := by rw [a_eq_card]; decide +kernel

@[category test, AMS 5]
theorem a_4 : a 4 = 128 := by rw [a_eq_card]; decide +kernel

/-- The list `L` is an *ordered partition of `s` into odd parts*: its members have odd size (in
particular they are nonempty), are pairwise disjoint and have union `s`. -/
def IsOddOrderedPartition {α : Type*} (s : Finset α) (L : List (Finset α)) : Prop :=
  (∀ B ∈ L, Odd #B) ∧ L.Pairwise Disjoint ∧ ∀ i, i ∈ s ↔ ∃ B ∈ L, i ∈ B

/-- The number of ordered partitions of `Fin n` into odd parts (A006154). -/
noncomputable def b (n : ℕ) : ℕ :=
  {L : List (Finset (Fin n)) | IsOddOrderedPartition univ L}.ncard

/-! ### Enumeration of the ordered partitions into odd parts -/

section oddPartitions

variable {α : Type*}

@[category API, AMS 5]
theorem isOddOrderedPartition_empty {L : List (Finset α)} :
    IsOddOrderedPartition ∅ L ↔ L = [] := by
  refine ⟨fun ⟨ho, _, hc⟩ ↦ List.eq_nil_iff_forall_not_mem.2 fun B hB ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := card_pos.1 (ho B hB).pos
    exact notMem_empty i ((hc i).2 ⟨B, hB, hi⟩)
  · rintro rfl
    simp [IsOddOrderedPartition]

variable [DecidableEq α]

@[category API, AMS 5]
theorem isOddOrderedPartition_cons {s B : Finset α} {L : List (Finset α)} :
    IsOddOrderedPartition s (B :: L) ↔ B ⊆ s ∧ Odd #B ∧ IsOddOrderedPartition (s \ B) L := by
  simp only [IsOddOrderedPartition, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp,
    List.pairwise_cons, mem_sdiff]
  constructor
  · rintro ⟨⟨ho, h1⟩, ⟨hd, h2⟩, h3⟩
    refine ⟨fun i hi ↦ (h3 i).2 (.inl hi), ho, h1, h2, fun i ↦ ?_⟩
    rw [h3 i]
    constructor
    · rintro ⟨hi | hi, hB⟩
      · exact absurd hi hB
      · exact hi
    · rintro ⟨C, hC, hi⟩
      exact ⟨.inr ⟨C, hC, hi⟩, fun hB ↦ disjoint_left.1 (hd C hC) hB hi⟩
  · rintro ⟨hB, ho, h1, h2, h3⟩
    refine ⟨⟨ho, h1⟩, ⟨fun C hC ↦ disjoint_left.2 fun i hi hi' ↦ ?_, h2⟩, fun i ↦ ?_⟩
    · exact ((h3 i).2 ⟨C, hC, hi'⟩).2 hi
    · rw [← h3 i]
      by_cases hi : i ∈ B
      · simp [hi, hB hi]
      · simp [hi]

/-- The ordered partitions of `s` into odd parts, for `#s ≤ k`. -/
def oddPartitions : ℕ → Finset α → Finset (List (Finset α))
  | 0, _ => {[]}
  | k + 1, s =>
    if s = ∅ then {[]} else
      {B ∈ s.powerset | Odd #B}.biUnion fun B ↦ (oddPartitions k (s \ B)).image (List.cons B)

@[category API, AMS 5]
theorem mem_oddPartitions {k : ℕ} {s : Finset α} (hs : #s ≤ k) {L : List (Finset α)} :
    L ∈ oddPartitions k s ↔ IsOddOrderedPartition s L := by
  induction k generalizing s L with
  | zero =>
    obtain rfl : s = ∅ := by simpa using hs
    rw [isOddOrderedPartition_empty, oddPartitions, mem_singleton]
  | succ k ih =>
    by_cases h0 : s = ∅
    · subst h0
      rw [isOddOrderedPartition_empty]
      simp [oddPartitions]
    have hk : ∀ B ⊆ s, Odd #B → #(s \ B) ≤ k := fun B hB ho ↦
      Nat.le_of_lt_succ ((card_lt_card (sdiff_ssubset hB (card_pos.1 ho.pos))).trans_le hs)
    simp only [oddPartitions, h0, ↓reduceIte, mem_biUnion, mem_filter, mem_powerset, mem_image]
    cases L with
    | nil => simpa [IsOddOrderedPartition, eq_empty_iff_forall_notMem] using h0
    | cons B L =>
      simp only [isOddOrderedPartition_cons, List.cons.injEq]
      constructor
      · rintro ⟨B, ⟨hB, ho⟩, L, hL, rfl, rfl⟩
        exact ⟨hB, ho, (ih (hk B hB ho)).1 hL⟩
      · rintro ⟨hB, ho, hL⟩
        exact ⟨B, ⟨hB, ho⟩, L, (ih (hk B hB ho)).2 hL, rfl, rfl⟩

end oddPartitions

/-- $b(n)$ is the cardinality of an explicit finite set. -/
@[category API, AMS 5]
theorem b_eq_card (n : ℕ) : b n = #(oddPartitions n (univ : Finset (Fin n))) := by
  rw [b, ← Set.ncard_coe_finset]
  congr 1
  ext L
  rw [mem_coe, mem_oddPartitions (card_fin n).le]
  rfl

@[category test, AMS 5]
theorem b_0 : b 0 = 1 := by rw [b_eq_card]; decide +kernel

@[category test, AMS 5]
theorem b_1 : b 1 = 1 := by rw [b_eq_card]; decide +kernel

@[category test, AMS 5]
theorem b_2 : b 2 = 2 := by rw [b_eq_card]; decide +kernel

@[category test, AMS 5]
theorem b_3 : b 3 = 7 := by rw [b_eq_card]; decide +kernel

@[category test, AMS 5]
theorem b_4 : b 4 = 32 := by rw [b_eq_card]; decide +kernel

/-! ### Stephan's conjecture -/

/--
"a(2*n) = 2^n * A006154(2*n), n>0 (conjectured)."
- Ralf Stephan, Apr 29 2004

The number of minimax trees on $2n$ nodes is $2^n$ times the number of ordered partitions of a
$2n$-set into odd parts. This is Conjecture 85 of [St04], which writes "$n$ nodes" for $2n$ nodes.
For $n = 0$ both sides are $1$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000032"]
theorem conjecture (n : ℕ) : a (2 * n) = 2 ^ n * b (2 * n) := by
  sorry

/-- The formal power series $\sinh x = (e^x - e^{-x}) / 2$. -/
noncomputable def sinh : ℚ⟦X⟧ := C (1 / 2) * (exp ℚ - rescale (-1) (exp ℚ))

@[category API, AMS 5]
theorem coeff_sinh (n : ℕ) : coeff n sinh = if Odd n then (n ! : ℚ)⁻¹ else 0 := by
  rw [sinh, coeff_C_mul, map_sub, coeff_rescale, coeff_exp]
  split_ifs with h
  · simp [h.neg_one_pow]
    ring
  · simp [(Nat.not_odd_iff_even.1 h).neg_one_pow]

/--
The conjecture in terms of generating functions, as in [St04]: the number of minimax trees on $2n$
nodes is $2^n \left[\frac{x^{2n}}{(2n)!}\right] \frac{1}{1 - \sinh x}$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000032"]
theorem conjecture.variants.egf (n : ℕ) :
    (a (2 * n) : ℚ) = 2 ^ n * ((2 * n)! * coeff (2 * n) (1 - sinh)⁻¹) := by
  sorry

end OeisA80795
