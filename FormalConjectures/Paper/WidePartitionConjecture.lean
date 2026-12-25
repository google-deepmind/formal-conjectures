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
# The wide partition conjecture

An integer partition $\lambda$ is *wide* if for every subpartition $\mu$ of $\lambda$ (a partition
whose multiset of parts is a submultiset of the parts of $\lambda$), $\mu$ dominates its conjugate
$\mu'$ in the dominance order. A *Latin tableau* of shape $\lambda$ is a filling of the Young
diagram of $\lambda$ such that the $i$-th row contains each of $1, \dots, \lambda_i$ exactly once
and no column contains a repeated entry. A partition is *Latin* if it admits a Latin tableau.

Every Latin partition is wide. Chow and Taylor conjectured that the converse holds: a partition
is wide if and only if it is Latin. The conjecture is related to Rota's basis conjecture, and is
still open; various classes of wide partitions are known to be Latin.

*References:*
* [Open Problem Garden] *Wide partition conjecture*.
  [openproblemgarden.org](https://www.openproblemgarden.org/op/wide_partition_conjecture)
* [CFGV03] Chow, T. Y., Fan, C. K., Goemans, M. X. and Vondrák, J. (2003). "Wide partitions,
  Latin tableaux, and Rota's basis conjecture." *Adv. in Appl. Math.* 31, pp. 334--358.
  [arXiv:math/0205288](https://arxiv.org/abs/math/0205288)
* [DFH+26] Daugherty, S., Fahnesock, M., Huxtable, S., Larson, M., Al Munayes, N. and
  Peacock, S. (2026). "Counting and constructing Latin tableaux."
  [arXiv:2610.29291](https://arxiv.org/abs/2610.29291)
-/

@[expose] public section

namespace WidePartitionConjecture

/-- The sum of the lengths of the first `k` rows of a Young diagram. -/
def partialRowSum (μ : YoungDiagram) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, μ.rowLen i

/-- `μ` **dominates** `ν` in the dominance (majorization) order: for every `k`, the sum of the
first `k` parts of `μ` is at least the sum of the first `k` parts of `ν`. -/
def Dominates (μ ν : YoungDiagram) : Prop :=
  ∀ k : ℕ, partialRowSum ν k ≤ partialRowSum μ k

/-- `ν` is a **subpartition** of `μ` if the multiset of parts of `ν` is a submultiset of the
parts of `μ`: each row of `ν` can be matched injectively to a row of `μ` of the same length. -/
def IsSubpartition (ν μ : YoungDiagram) : Prop :=
  ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i, ν.rowLen i = μ.rowLen (f i)

/-- A partition is **wide** if every subpartition dominates its conjugate. -/
def IsWide (μ : YoungDiagram) : Prop :=
  ∀ ν : YoungDiagram, IsSubpartition ν μ → Dominates ν ν.transpose

/-- `T` is a **Latin tableau** of shape `μ`: the `i`-th row of `μ` contains each of the numbers
`1, …, μ.rowLen i` exactly once, and no column of `μ` contains a repeated entry. -/
def IsLatinTableau (μ : YoungDiagram) (T : ℕ × ℕ → ℕ) : Prop :=
  (∀ i j, j < μ.rowLen i → 1 ≤ T (i, j) ∧ T (i, j) ≤ μ.rowLen i) ∧
  (∀ i j j', j < μ.rowLen i → j' < μ.rowLen i → T (i, j) = T (i, j') → j = j') ∧
  (∀ i i' j, i < μ.colLen j → i' < μ.colLen j → T (i, j) = T (i', j) → i = i')

/-- A partition is **Latin** if it admits a Latin tableau. -/
def IsLatin (μ : YoungDiagram) : Prop :=
  ∃ T : ℕ × ℕ → ℕ, IsLatinTableau μ T

/--
**The wide partition conjecture** (Chow–Taylor).

An integer partition is wide if and only if it is Latin.
-/
@[category research open, AMS 5]
theorem wide_partition_conjecture : ∀ μ : YoungDiagram, IsWide μ ↔ IsLatin μ := by
  sorry


/-- The Young diagram of the partition $(n)$, a single row of `n` cells. -/
def singleRow (n : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens [n] (by simp [List.sortedGE_iff_pairwise])

@[category API, AMS 5]
lemma singleRow_rowLen (n i : ℕ) : (singleRow n).rowLen i = if i = 0 then n else 0 := by
  rcases i with _ | i
  · simpa [singleRow] using YoungDiagram.rowLen_ofRowLens (w := [n]) (hw := by simp [List.sortedGE_iff_pairwise]) ⟨0, by simp⟩
  · simp only [Nat.succ_ne_zero, ite_false]
    by_contra h
    have hmem : (i + 1, 0) ∈ singleRow n := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
    rw [singleRow, YoungDiagram.mem_ofRowLens] at hmem
    obtain ⟨h1, -⟩ := hmem
    simp at h1

@[category API, AMS 5]
lemma singleRow_colLen (n j : ℕ) : (singleRow n).colLen j = if j < n then 1 else 0 := by
  split_ifs with hj
  · have hmem : (0, j) ∈ singleRow n := by
      rw [singleRow, YoungDiagram.mem_ofRowLens]
      exact ⟨by simp, by simpa using hj⟩
    have h1 : 1 ≤ (singleRow n).colLen j := YoungDiagram.mem_iff_lt_colLen.mp hmem
    have h2 : (singleRow n).colLen j ≤ 1 := by
      by_contra h2
      have hmem1 : (1, j) ∈ singleRow n :=
        YoungDiagram.mem_iff_lt_colLen.mpr (show 1 < (singleRow n).colLen j by omega)
      rw [singleRow, YoungDiagram.mem_ofRowLens] at hmem1
      have hlt := hmem1.1
      simp at hlt
    omega
  · by_contra h
    have hmem : (0, j) ∈ singleRow n :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h)
    rw [singleRow, YoungDiagram.mem_ofRowLens] at hmem
    have hjn := hmem.2
    simp at hjn
    exact hj hjn

/-- A single row, filled with `1, 2, 3, …` from left to right, is a Latin tableau. -/
@[category test, AMS 5]
theorem isLatinTableau_singleRow (n : ℕ) : IsLatinTableau (singleRow n) (fun c => c.2 + 1) := by
  refine ⟨fun i j hj => ?_, fun i j j' hj hj' h => by simpa using h, fun i i' j hi hi' h => ?_⟩
  · rw [singleRow_rowLen] at hj
    rw [singleRow_rowLen]
    split_ifs at hj ⊢
    · dsimp only
      omega
    · exact absurd hj (Nat.not_lt_zero _)
  · rw [singleRow_colLen] at hi hi'
    have hle : ∀ m, m < (if j < n then 1 else 0) → m = 0 := by
      intro m hm
      split_ifs at hm <;> omega
    have hi0 := hle i hi
    have hi0' := hle i' hi'
    omega

/-- Every single-row partition is Latin. -/
@[category test, AMS 5]
theorem isLatin_singleRow (n : ℕ) : IsLatin (singleRow n) :=
  ⟨_, isLatinTableau_singleRow n⟩

end WidePartitionConjecture
