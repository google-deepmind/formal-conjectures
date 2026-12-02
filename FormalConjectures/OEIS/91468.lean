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
# Number of unlabeled alternating octopuses with $n$ black nodes and $n$ white nodes

An *octopus* [BLL98] is an oriented cycle of one or more nodes, each of which is the head of a
*tentacle*, a chain of one or more nodes. It is *alternating* if its nodes are colored black and
white in such a way that adjacent nodes, along the tentacles and along the cycle, have different
colors. An unlabeled octopus is given by the cyclic sequence of its tentacles, each of them being
the list of its colors, starting at the head. We write $a(n)$ for the number of unlabeled
alternating octopuses with $n$ black and $n$ white nodes, and $b(n)$ for the number of necklaces
with $n$ black and $n$ white beads ([A003239](https://oeis.org/A003239)).

*References:*
- [A091468](https://oeis.org/A091468)
- [A091467](https://oeis.org/A091467)
- [A003239](https://oeis.org/A003239)
- [BLL98] F. Bergeron, G. Labelle and P. Leroux,
  *Combinatorial Species and Tree-like Structures*, Cambridge University Press, 1998.
- [St04] R. Stephan,
  [*Prove or disprove. 100 conjectures from the OEIS*](https://arxiv.org/abs/math/0409509),
  arXiv:math/0409509 (2004).
- [Xu26] Y. Xu,
  [*A Proof of the Conjectured Formula for OEIS A091468*](https://doi.org/10.5281/zenodo.22070844),
  Zenodo (2026).
-/

@[expose] public section

namespace OeisA91468

open Finset
open scoped Nat

/-- The cycle `o` of lists of colors (`true` is black and `false` is white) is an *alternating
octopus*: it has at least one tentacle, no tentacle is empty, adjacent nodes of a tentacle have
different colors, and the heads of consecutive tentacles have different colors. The first entry of
a list is the head of the tentacle, that is, its node on the cycle. -/
def IsAlternatingOctopus (o : Cycle (List Bool)) : Prop :=
  o ≠ .nil ∧ (∀ t ∈ o, t ≠ [] ∧ t.IsChain (· ≠ ·)) ∧ o.Chain fun t u ↦ t.head? ≠ u.head?

/-- The number of nodes of color `c`. -/
def nodes (c : Bool) (o : Cycle (List Bool)) : ℕ :=
  (o.toMultiset.map (List.count c)).sum

/-- The number of unlabeled alternating octopuses with $n$ black and $k$ white nodes (A091467). -/
noncomputable def octopuses (n k : ℕ) : ℕ :=
  {o | IsAlternatingOctopus o ∧ nodes true o = n ∧ nodes false o = k}.ncard

/-- The number of unlabeled alternating octopuses with $n$ black and $n$ white nodes. -/
noncomputable def a (n : ℕ) : ℕ := octopuses n n

/-! ### Enumeration of the octopuses -/

/-- The lists of nonempty alternating lists of colors with `N` entries altogether. -/
def chains : ℕ → List (List (List Bool))
  | 0 => [[]]
  | N + 1 => (chains N).flatMap fun L ↦ [true, false].flatMap fun c ↦ ([c] :: L) ::
      match L with
      | [] => []
      | t :: L => if t.head? = some c then [] else [(c :: t) :: L]

@[category API, AMS 5]
theorem mem_chains {N : ℕ} {L : List (List Bool)} :
    L ∈ chains N ↔ (∀ t ∈ L, t ≠ [] ∧ t.IsChain (· ≠ ·)) ∧ L.flatten.length = N := by
  induction N generalizing L with
  | zero => cases L <;> simp +contextual [chains]
  | succ N ih =>
    simp only [chains, List.mem_flatMap, ih]
    constructor
    · rintro ⟨M, ⟨hM, rfl⟩, c, -, hL⟩
      rcases List.mem_cons.1 hL with rfl | hL
      · simpa using hM
      · rcases M with _ | ⟨t, M⟩
        · simp at hL
        · dsimp only at hL
          split_ifs at hL with hc
          · simp at hL
          · obtain rfl := List.mem_singleton.1 hL
            rw [List.forall_mem_cons] at hM
            refine ⟨List.forall_mem_cons.2 ⟨⟨by simp, List.isChain_cons.2 ⟨?_, hM.1.2⟩⟩, hM.2⟩,
              by simp⟩
            rintro d hd rfl
            exact hc hd
    · rintro ⟨hL, hN⟩
      rcases L with _ | ⟨_ | ⟨c, t⟩, L⟩
      · simp at hN
      · simp at hL
      · rw [List.forall_mem_cons] at hL
        have hc : c ∈ [true, false] := by cases c <;> simp
        by_cases ht : t = []
        · subst ht
          exact ⟨L, ⟨hL.2, by simpa using hN⟩, c, hc, by simp⟩
        · have h1 := List.isChain_cons.1 hL.1.2
          refine ⟨t :: L, ⟨List.forall_mem_cons.2 ⟨⟨ht, h1.2⟩, hL.2⟩, by simpa using hN⟩, c, hc, ?_⟩
          have h2 : t.head? ≠ some c := fun h ↦ h1.1 c h rfl
          simp [h2]

@[category API, AMS 5]
theorem nodes_coe (c : Bool) (L : List (List Bool)) : nodes c L = L.flatten.count c := by
  simp [nodes, List.count_flatten]

/-- The number of octopuses is the cardinality of an explicit finite set. -/
@[category API, AMS 5]
theorem octopuses_eq_card (n k : ℕ) : octopuses n k =
    #(((chains (n + k)).filter fun L ↦ L ≠ [] ∧ L.flatten.count true = n ∧
      (L ++ L.take 1).IsChain fun t u ↦ t.head? ≠ u.head?).map
        ((↑) : List (List Bool) → Cycle (List Bool))).toFinset := by
  have key : ∀ L : List (List Bool),
      IsAlternatingOctopus L ∧ nodes true L = n ∧ nodes false L = k ↔
        L ∈ chains (n + k) ∧ L ≠ [] ∧ L.flatten.count true = n ∧
          (L ++ L.take 1).IsChain fun t u ↦ t.head? ≠ u.head? := fun L ↦ by
    have h1 := List.count_add_count_not L.flatten true
    rw [Bool.not_true] at h1
    cases L with
    | nil => simp [IsAlternatingOctopus]
    | cons t L =>
      simp only [IsAlternatingOctopus, Cycle.chain_coe_cons, ne_eq, Cycle.coe_eq_nil,
        Cycle.mem_coe_iff, nodes_coe, mem_chains, reduceCtorEq, not_false_eq_true, true_and]
      constructor
      · rintro ⟨⟨h2, h3⟩, rfl, rfl⟩
        exact ⟨⟨h2, h1.symm⟩, rfl, h3⟩
      · rintro ⟨⟨h2, h3⟩, rfl, h4⟩
        exact ⟨⟨h2, h4⟩, rfl, by omega⟩
  rw [octopuses, ← Set.ncard_coe_finset]
  congr 1
  ext o
  rw [mem_coe, List.mem_toFinset, List.mem_map]
  simp only [List.mem_filter, decide_eq_true_eq, ← key]
  constructor
  · intro ho
    obtain ⟨L, rfl⟩ : ∃ L : List (List Bool), ↑L = o := Quotient.exists_rep o
    exact ⟨L, ho, rfl⟩
  · rintro ⟨L, hL, rfl⟩
    exact hL

@[category test, AMS 5]
theorem a_0 : a 0 = 0 := by rw [a, octopuses_eq_card]; decide +kernel

@[category test, AMS 5]
theorem a_1 : a 1 = 1 := by rw [a, octopuses_eq_card]; decide +kernel

@[category test, AMS 5]
theorem a_2 : a 2 = 4 := by rw [a, octopuses_eq_card]; decide +kernel

@[category test, AMS 5]
theorem a_3 : a 3 = 10 := by rw [a, octopuses_eq_card]; decide +kernel

@[category test, AMS 5]
theorem a_4 : a 4 = 28 := by rw [a, octopuses_eq_card]; decide +kernel

/-- The number of necklaces with $n$ black and $n$ white beads (A003239). -/
noncomputable def b (n : ℕ) : ℕ :=
  {c : Cycle Bool | c.toMultiset.count true = n ∧ c.toMultiset.count false = n}.ncard

/-! ### Enumeration of the necklaces -/

/-- The words of length `N` with two letters. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | N + 1 => (words N).flatMap fun l ↦ [true :: l, false :: l]

@[category API, AMS 5]
theorem mem_words {N : ℕ} {l : List Bool} : l ∈ words N ↔ l.length = N := by
  induction N generalizing l with
  | zero => simp [words]
  | succ N ih => rcases l with _ | ⟨_ | _, l⟩ <;> simp [words, ih]

/-- The number of necklaces is the cardinality of an explicit finite set. -/
@[category API, AMS 5]
theorem b_eq_card (n : ℕ) : b n =
    #(((words (n + n)).filter fun l ↦ l.count true = n).map
      ((↑) : List Bool → Cycle Bool)).toFinset := by
  have key : ∀ l : List Bool, (l : Cycle Bool).toMultiset.count true = n ∧
      (l : Cycle Bool).toMultiset.count false = n ↔ l ∈ words (n + n) ∧ l.count true = n :=
    fun l ↦ by
      have h1 := List.count_add_count_not l true
      rw [Bool.not_true] at h1
      rw [Cycle.coe_toMultiset, Multiset.coe_count, Multiset.coe_count, mem_words]
      omega
  rw [b, ← Set.ncard_coe_finset]
  congr 1
  ext c
  rw [mem_coe, List.mem_toFinset, List.mem_map]
  simp only [List.mem_filter, decide_eq_true_eq, ← key]
  constructor
  · intro hc
    obtain ⟨l, rfl⟩ : ∃ l : List Bool, ↑l = c := Quotient.exists_rep c
    exact ⟨l, hc, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact hl

@[category test, AMS 5]
theorem b_0 : b 0 = 1 := by rw [b_eq_card]; decide +kernel

@[category test, AMS 5]
theorem b_1 : b 1 = 1 := by rw [b_eq_card]; decide +kernel

@[category test, AMS 5]
theorem b_2 : b 2 = 2 := by rw [b_eq_card]; decide +kernel

@[category test, AMS 5]
theorem b_3 : b 3 = 4 := by rw [b_eq_card]; decide +kernel

@[category test, AMS 5]
theorem b_4 : b 4 = 10 := by rw [b_eq_card]; decide +kernel

/-! ### Stephan's conjecture -/

/--
"a(n) = 3*A003239(n) - 2. - Ralf Stephan, Feb 06 2004
[Proved in Xu (2026). - Yang Xu, Aug 24 2026]"

For $n \geq 1$ the number of unlabeled alternating octopuses with $n$ black and $n$ white nodes is
three times the number of necklaces with $n$ black and $n$ white beads, minus two. This is
Conjecture 86 of [St04], and [Xu26] gives a proof. For $n = 0$ there are no octopuses, and there is
one necklace.
-/
@[category research solved, AMS 5]
theorem conjecture {n : ℕ} (hn : 0 < n) : (a n : ℤ) = 3 * b n - 2 := by
  sorry

/--
The conjecture in the form of [St04], formula (86): for $n \geq 1$ the number of unlabeled
alternating octopuses with $n$ black and $n$ white nodes is
$$-2 + 3 \sum_{d \mid n} \frac{\varphi(n/d) \binom{2d}{d}}{2n}.$$
-/
@[category research solved, AMS 5]
theorem conjecture.variants.divisor_sum {n : ℕ} (hn : 0 < n) :
    (a n : ℚ) = -2 + 3 * ∑ d ∈ n.divisors, (φ (n / d) * (2 * d).choose d / (2 * n) : ℚ) := by
  sorry

end OeisA91468
