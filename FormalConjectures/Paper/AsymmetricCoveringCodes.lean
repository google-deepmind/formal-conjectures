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
# Binary asymmetric covering codes of length nine

We identify a word with its support. A downward error changes a one to a zero.
What is the minimum number of codewords needed to cover every nine-bit word
with at most two such errors?

* P. Gaur, [Formal weight-profile bounds and small binary asymmetric covering codes](https://github.com/pragyaangaur/discrete-geometry/blob/df24597384c5a9907beaff6f8a0f1f95416c1658/finite-geometry/manuscripts/asymmetric-cover-profiles/paper.pdf),
  Theorems 1 and 2.
* D. Anikait, [A hybrid verification of $D(8,2)=23$ for radius-two binary asymmetric covering codes](https://github.com/pragyaangaur/discrete-geometry/blob/748a417258f51a0aa277b40270f67b12c62f2866/finite-geometry/manuscripts/asymmetric-cover-profile-exact-eight/paper.pdf),
  Theorem 1 and Corollary 1.
* J. Cooper, R. Ellis and A. Kahng,
  [Asymmetric binary covering codes](https://arxiv.org/abs/math/0309081), Table 1.
-/

@[expose] public section

namespace AsymmetricCoveringCodes

/-- Every target is obtained from a codeword by deleting at most two elements
of its support. -/
def Covers {n : ℕ} (C : Finset (Finset (Fin n))) : Prop :=
  ∀ x : Finset (Fin n), ∃ c ∈ C, x ⊆ c ∧ c.card ≤ x.card + 2

/-- The all-ones word can only be covered by itself. -/
@[category API, AMS 5 94]
theorem univ_mem {n : ℕ} {C : Finset (Finset (Fin n))} (h : Covers C) :
    Finset.univ ∈ C := by
  obtain ⟨c, hc, hsub, _⟩ := h Finset.univ
  exact (Finset.eq_univ_of_forall fun i => hsub (Finset.mem_univ i)) ▸ hc

/-- Counting targets of weight $r$ gives the first inequality of Theorem 1.
A word of weight greater than $r+2$ cannot cover any such target. -/
@[category API, AMS 5 94]
theorem rank_bound {n : ℕ} {C : Finset (Finset (Fin n))} (h : Covers C) (r : ℕ) :
    n.choose r ≤ ∑ c ∈ C, if c.card ≤ r + 2 then c.card.choose r else 0 := by
  let layer (c : Finset (Fin n)) := if c.card ≤ r + 2 then c.powersetCard r else ∅
  have sub : (Finset.univ : Finset (Fin n)).powersetCard r ⊆ C.biUnion layer := by
    intro x hx
    have size := (Finset.mem_powersetCard.mp hx).2
    obtain ⟨c, hc, hxc, hsize⟩ := h x
    rw [size] at hsize
    exact Finset.mem_biUnion.mpr ⟨c, hc, by simp [layer, hsize, hxc, size]⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  simpa [layer, Finset.card_powersetCard, apply_ite Finset.card] using bound

/-- The length-eight witness from Gaur, Theorem 2, also used by Anikait, Theorem 1. -/
private def code8 : Finset (Finset (Fin 8)) :=
  let words : Finset ℕ :=
    {31, 41, 46, 66, 79, 101, 111, 115, 124, 143, 147, 148, 189, 190, 216,
     221, 222, 227, 236, 240, 247, 251, 255}
  words.image fun w => Finset.univ.filter fun i : Fin 8 => w.testBit i.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The upper bound in $D(8,2)=23$. Anikait's matching lower bound uses external
SAT certificates in addition to Lean. -/
@[category test, AMS 5 94]
theorem twenty_three_suffice : ∃ C : Finset (Finset (Fin 8)), Covers C ∧ C.card = 23 := by
  refine ⟨code8, ?_, by decide⟩
  unfold Covers
  decide

/-- The length-nine witness from Theorem 2. Bit $i$ records membership of coordinate $i$. -/
private def code9 : Finset (Finset (Fin 9)) :=
  let words : Finset ℕ :=
    {55, 57, 75, 103, 115, 126, 133, 136, 155, 166, 175, 212, 221, 246,
     247, 248, 269, 274, 302, 315, 348, 352, 374, 379, 383, 396, 415,
     423, 433, 445, 451, 463, 469, 474, 489, 493, 506, 507, 510, 511}
  words.image fun w => Finset.univ.filter fun i : Fin 9 => w.testBit i.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Forty codewords suffice to cover all $512$ targets. -/
@[category test, AMS 5 94]
theorem forty_suffice : ∃ C : Finset (Finset (Fin 9)), Covers C ∧ C.card = 40 := by
  refine ⟨code9, ?_, by decide⟩
  unfold Covers
  decide

/-- The unknown minimum cardinality. -/
def length_nine.answer : ℕ := by sorry

/-- Determine $D(9,2)$, the minimum size of a binary downward cover of length
nine and radius two. Anikait, Corollary 1, gives the lower bound in
$36 ≤ D(9,2) ≤ 40$. The upper bound follows from the witness above. -/
@[category research open, question value, AMS 5 94]
theorem length_nine :
    IsLeast {m : ℕ | ∃ C : Finset (Finset (Fin 9)), Covers C ∧ C.card = m}
      length_nine.answer := by
  sorry

end AsymmetricCoveringCodes
