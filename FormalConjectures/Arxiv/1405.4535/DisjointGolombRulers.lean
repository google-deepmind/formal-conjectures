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
# Disjoint Golomb rulers

A family of disjoint Golomb rulers consists of pairwise disjoint sets of marks, each with
unique positive differences. Let $H(I,J)$ be the least positive interval size that contains
$I$ disjoint rulers with $J$ marks each. The disjoint-ruler conjecture asked whether every set of
$H(I,J)$ positive integers contains such a family. It is false for $I = 2$, $J = 9$, where
$H(2,9) = 46$ yet the $46$-element set $\{1,\ldots,47\} \setminus \{2\}$ contains no two disjoint
$9$-mark Golomb rulers.

*References:*
* B. Xiu, C. Fan and M. Liang,
  [On Disjoint Golomb Rulers](https://arxiv.org/abs/1405.4535), Conjecture 1.
* X. Xu, B. Xiu, C. Fan and M. Liang,
  [Some constructive results on Disjoint Golomb Rulers](https://arxiv.org/abs/2409.14409),
  Conjectures 1, 2, 3 and 5.

The declarations for Conjectures 2, 3 and 5 below share the predicates of Conjecture 1. A family
is *regular* when the ambient interval of the family has size $I \cdot J$, so the equality
$H(I,J) = I \cdot J$ says that a regular family exists.
-/

@[expose] public section

namespace Arxiv.«1405.4535»

/-- A family of $I$ disjoint $J$-mark Golomb rulers contained in the finite set $A$. -/
def IsDGRFamily (I J : ℕ) (A : Finset ℕ) (R : Finset (Finset ℕ)) : Prop :=
  R.card = I ∧
    (∀ r ∈ R, r ⊆ A ∧ r.card = J ∧ IsSidon (r : Set ℕ)) ∧
    ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint r s

instance (I J : ℕ) (A : Finset ℕ) (R : Finset (Finset ℕ)) :
    Decidable (IsDGRFamily I J A R) := by
  unfold IsDGRFamily
  infer_instance

/-- The set $A$ contains $I$ disjoint $J$-mark Golomb rulers. -/
def HasDGRIn (I J : ℕ) (A : Finset ℕ) : Prop :=
  ∃ R : Finset (Finset ℕ), IsDGRFamily I J A R

/-- The interval $\{1,\ldots,N\}$ is the smallest positive interval admitting the family. -/
def IsLeastDGRScope (I J N : ℕ) : Prop :=
  0 < N ∧ HasDGRIn I J (Finset.Icc 1 N) ∧
    ∀ M : ℕ, 0 < M → M < N → ¬ HasDGRIn I J (Finset.Icc 1 M)

/-- A member of the family has exactly the prescribed number of marks. -/
@[category API, AMS 5 11 94]
theorem member_card {I J : ℕ} {A : Finset ℕ} {R : Finset (Finset ℕ)}
    (h : IsDGRFamily I J A R) {r : Finset ℕ} (hr : r ∈ R) : r.card = J :=
  (h.2.1 r hr).2.1

/-- The $I$ disjoint rulers use exactly $IJ$ distinct marks in the ambient set. -/
@[category API, AMS 5 11 94]
theorem IsDGRFamily.mul_le_card {I J : ℕ} {A : Finset ℕ} {R : Finset (Finset ℕ)}
    (h : IsDGRFamily I J A R) : I * J ≤ A.card := by
  have hd : (R : Set (Finset ℕ)).PairwiseDisjoint id :=
    fun r hr s hs hrs => h.2.2 r hr s hs hrs
  calc
    I * J = ∑ _r ∈ R, J := by simp [h.1]
    _ = ∑ r ∈ R, r.card := Finset.sum_congr rfl fun r hr => (member_card h hr).symm
    _ = (R.biUnion id).card := (Finset.card_biUnion hd).symm
    _ ≤ A.card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨r, hr, har⟩ := Finset.mem_biUnion.mp ha
      exact (h.2.1 r hr).1 har

/-- Two disjoint three-mark rulers attain the lower bound of six marks. -/
@[category test, AMS 5 11 94]
theorem two_three_mark_rulers :
    IsDGRFamily 2 3 (Finset.Icc 1 6) {{1, 2, 4}, {3, 5, 6}} := by
  decide

/-- The familiar ruler $\{1,2,5,7\}$ has four distinct marks and unique differences. -/
@[category test, AMS 5 11 94]
theorem four_mark_ruler :
    IsDGRFamily 1 4 {1, 2, 5, 7} {{1, 2, 5, 7}} := by
  decide

/-- Two disjoint two-mark rulers fit in the four-element interval. -/
@[category test, AMS 5 11 94]
theorem two_disjoint_pairs :
    IsDGRFamily 2 2 {1, 2, 3, 4} {{1, 2}, {3, 4}} := by
  decide

/-- The repeated distance in a three-term arithmetic progression is forbidden. -/
@[category test, AMS 5 11 94]
theorem arithmetic_progression_not_ruler :
    ¬ IsDGRFamily 1 3 {1, 2, 3} {{1, 2, 3}} := by
  decide

/-- Individual rulers may not share a mark. -/
@[category test, AMS 5 11 94]
theorem overlapping_pairs_not_disjoint :
    ¬ IsDGRFamily 2 2 {1, 2, 3} {{1, 2}, {2, 3}} := by
  decide

/-- A singleton is the smallest positive-mark ruler. -/
@[category test, AMS 5 11 94]
theorem singleton_ruler : IsDGRFamily 1 1 {1} {{1}} := by
  decide

/-- An empty family cannot represent a positive number of rulers. -/
@[category test, AMS 5 11 94]
theorem empty_family_not_one : ¬ IsDGRFamily 1 1 {1} ∅ := by
  decide

/-- Disjoint rulers may have the same distance between different pairs of marks. -/
@[category test, AMS 5 11 94]
theorem shared_distance_allowed :
    IsDGRFamily 2 2 {1, 2, 4, 5} {{1, 2}, {4, 5}} := by
  decide

set_option linter.style.formal_proof_palomar false in
/--
Conjecture 1 of [arXiv:1405.4535](https://arxiv.org/abs/1405.4535) and
[arXiv:2409.14409](https://arxiv.org/abs/2409.14409) asserted that for positive $I$ and $J$, every
set of $H(I,J)$ positive integers contains $I$ disjoint $J$-mark Golomb rulers (with the minimum
defining $H(I,J)$ stated explicitly). This is false for $I = 2$ and $J = 9$: $H(2,9) = 46$,
witnessed in $\{1,\ldots,46\}$ by $\{1,4,10,18,20,33,40,44,45\}$ and
$\{2,3,7,14,27,29,37,43,46\}$, whereas the $46$-element set $\{1,\ldots,47\} \setminus \{2\}$
contains no two disjoint $9$-mark Golomb rulers.
-/
@[category research solved, AMS 5 11 94, formal_proof using lean4 at
  "https://github.com/shubhamphal/disjoint-golomb-rulers/blob/c7df4fb2d6af9b8b22d63577065eb4e2b9681d49/DisjointGolombRulers.lean#L1523"]
theorem disjoint_golomb_rulers :
    ¬ ∀ I J : ℕ, 0 < I → 0 < J →
      ∃ N : ℕ, IsLeastDGRScope I J N ∧
        ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) → A.card = N → HasDGRIn I J A := by
  sorry

/-- **Conjecture 2** of Xu, Xiu, Fan and Liang. $H(I+1,J) \le H(I,J) + J$ for $I \ge 1$ and
$J \ge 3$. -/
@[category research open, AMS 5 11]
theorem H_succ_le (I J N M : ℕ) (hI : 1 ≤ I) (hJ : 3 ≤ J)
    (hN : IsLeastDGRScope I J N) (hM : IsLeastDGRScope (I + 1) J M) :
    M ≤ N + J := by
  sorry

/-- **Conjecture 3** of Xu, Xiu, Fan and Liang. If $H(I_0,J) = I_0 J$, that is, a regular family
exists for $(I_0,J)$, then $H(I,J) = IJ$ for every $I > I_0$. -/
@[category research open, AMS 5 11]
theorem regular_of_regular (I₀ J I : ℕ) (h₀ : IsLeastDGRScope I₀ J (I₀ * J)) (hI : I₀ < I) :
    IsLeastDGRScope I J (I * J) := by
  sorry

/-- **Conjecture 5** of Xu, Xiu, Fan and Liang. $H(I, I+2) = I(I+2)$ for every $I \ge 4$. The paper
notes that it holds for $I \in \{4,5,6,7\}$. -/
@[category research open, AMS 5 11]
theorem H_eq_mul_add_two (I : ℕ) (hI : 4 ≤ I) :
    IsLeastDGRScope I (I + 2) (I * (I + 2)) := by
  sorry

end Arxiv.«1405.4535»
