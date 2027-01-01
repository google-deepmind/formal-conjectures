/-
Copyright 2027 The Formal Conjectures Authors.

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
# Shortest linear symbol-pair codes

* P. Gaur, [Formal averaging bounds for cyclic symbol-window codes](https://github.com/pragyaangaur/discrete-geometry/blob/880a810ea98c2edc46dd972b3644f54c6f59d9c5/finite-geometry/manuscripts/window-plotkin/paper.pdf),
  Section 2 and [Question F35](https://github.com/pragyaangaur/discrete-geometry/blob/880a810ea98c2edc46dd972b3644f54c6f59d9c5/QUESTIONS.md#f35).
-/

@[expose] public section

namespace SymbolPairCodes

open Finset

variable {K : Type} [Field K] [Fintype K] {k n : ℕ}

/-- Read adjacent coordinates of the encoded message. Addition in `Fin n` wraps around. -/
def readPair [NeZero n] (E : (Fin k → K) →ₗ[K] (Fin n → K)) (i : Fin n) :
    (Fin k → K) →ₗ[K] K × K :=
  ((LinearMap.proj i).comp E).prod ((LinearMap.proj (i + 1)).comp E)

open Classical in
/-- The number of cyclic pairs different from the zero pair. -/
noncomputable def pairWeight [NeZero n] (E : (Fin k → K) →ₗ[K] (Fin n → K))
    (x : Fin k → K) : ℕ :=
  #{i | readPair E i x ≠ 0}

open Classical in
/-- A pair read has at most $q^2$ possible outputs, so its kernel has at least
$q^{k-2}$ messages when $k ≥ 2$. -/
@[category API, AMS 5 94]
theorem zeros [NeZero n] (E : (Fin k → K) →ₗ[K] (Fin n → K)) (hk : 2 ≤ k)
    (i : Fin n) :
    Fintype.card K ^ (k - 2) ≤ #{x | readPair E i x = 0} := by
  let f := (readPair E i).toAddMonoidHom
  have hr : Nat.card f.range ≤ Fintype.card K ^ 2 := by
    simpa [Nat.card_eq_fintype_card, sq] using
      Nat.card_le_card_of_injective (fun x : f.range => (x : K × K)) Subtype.val_injective
  have hker : Nat.card f.ker = #{x | readPair E i x = 0} := by
    change Nat.card {x : Fin k → K // readPair E i x = 0} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hker]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := K)) 2)
  rw [← pow_add, Nat.sub_add_cancel hk]
  have he := AddSubgroup.card_ker_mul_card_range f
  rw [show Nat.card (Fin k → K) = Fintype.card K ^ k by
    simp [Nat.card_eq_fintype_card]] at he
  exact he.ge.trans (Nat.mul_le_mul_left _ hr)

/-- The cyclic averaging bound of Section 2 for linear codes with pair distance
at least $d$. Count the nonzero reads first by message, then by position. -/
@[category API, AMS 5 94]
theorem pair_bound [NeZero n] (E : (Fin k → K) →ₗ[K] (Fin n → K)) (hk : 2 ≤ k)
    {d : ℕ} (hd : ∀ x ≠ 0, d ≤ pairWeight E x) :
    (Fintype.card K ^ k - 1) * d ≤ n * (Fintype.card K ^ k - Fintype.card K ^ (k - 2)) := by
  classical
  have hpos (i : Fin n) :
      #{x | readPair E i x ≠ 0} ≤ Fintype.card K ^ k - Fintype.card K ^ (k - 2) := by
    have h := card_filter_add_card_filter_not (s := univ) (fun x => readPair E i x = 0)
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin] at h
    have hz := zeros E hk i
    simp only [ne_eq]
    omega
  calc
    _ = ∑ _x ∈ (univ : Finset (Fin k → K)).erase 0, d := by simp
    _ ≤ ∑ x : Fin k → K, pairWeight E x :=
      (sum_le_sum (fun x hx => hd x (mem_erase.mp hx).1)).trans
        (sum_le_sum_of_subset (erase_subset _ _))
    _ = ∑ i : Fin n, #{x | readPair E i x ≠ 0} := by
      simp only [pairWeight, card_filter]
      rw [sum_comm]
    _ ≤ ∑ _i : Fin n, (Fintype.card K ^ k - Fintype.card K ^ (k - 2)) :=
      sum_le_sum fun i _ => hpos i
    _ = _ := by simp

/-- Feasible lengths for dimension $k$ and minimum pair distance at least $d$.
By linearity it suffices to test nonzero messages against zero. -/
def lengths (K : Type) [Field K] (k d : ℕ) : Set ℕ :=
  {n | ∃ _ : NeZero n, ∃ E : (Fin k → K) →ₗ[K] (Fin n → K),
    Function.Injective E ∧ ∀ x ≠ 0, d ≤ pairWeight E x}

/-- The shortest length as a function of the alphabet size, dimension and distance. -/
def shortest.answer : ℕ → ℕ → ℕ → ℕ := by sorry

/-- Question F35, pair case. Determine the shortest length of a linear symbol-pair
code over a nonbinary finite field for dimension at least four and distance at least two. -/
@[category research open, question value, AMS 5 94]
theorem shortest (hq : 2 < Fintype.card K) (hk : 4 ≤ k) {d : ℕ} (hd : 2 ≤ d) :
    IsLeast (lengths K k d) (shortest.answer (Fintype.card K) k d) := by
  sorry

end SymbolPairCodes
