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
# Superpermutations

A *superpermutation* on $n$ symbols is a string that contains every permutation of the $n$
symbols as a contiguous substring (consecutive occurrences may overlap). The shortest
superpermutations on $n$ symbols have length $1! + 2! + \cdots + n!$ for $1 \le n \le 5$, namely
$1, 3, 9, 33, 153$, but for $n = 6$ a superpermutation of length $872 < 873$ is known. For
$n > 5$ the length of a shortest superpermutation is not known.

The best known general bounds are
$n! + (n-1)! + (n-2)! + n - 3 \le s(n)$ (Anonymous 4chan poster, 2011) and
$s(n) \le \lceil n!\,(1 + 1/2 + \cdots + 1/(n-3))\rceil + n - 3 + \sum_{k=3}^{n-3} k!$ for
$n \ge 7$ (Houston, Pantone and Vatter).

*References:*
- [Wikipedia: Superpermutation](https://en.wikipedia.org/wiki/Superpermutation)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- [OEIS A180632](https://oeis.org/A180632)
- R. Houston, *Tackling the Minimal Superpermutation Problem*, arXiv:1408.5108.
- [Egan, *Superpermutations*](http://www.gregegan.net/SCIENCE/Superpermutations/Superpermutations.html)
-/

@[expose] public section

namespace Superpermutations

/-- A superpermutation on `n` symbols is a word `w` such that every ordering of the `n` symbols
occurs in `w` as a contiguous block. -/
def IsSuperpermutation (n : ℕ) (w : List (Fin n)) : Prop :=
  ∀ p : List (Fin n), p.Perm (List.finRange n) → p <:+: w

/-- The length $s(n)$ of a shortest superpermutation on `n` symbols. -/
noncomputable def superpermutationLength (n : ℕ) : ℕ :=
  sInf {l : ℕ | ∃ w : List (Fin n), w.length = l ∧ IsSuperpermutation n w}

/-- The answer to the superpermutation problem. -/
def superpermutation_problem.answer : ℕ → ℕ := sorry

/--
**The superpermutation problem.** What is the length $s(n)$ of a shortest string on $n$ symbols
that contains every permutation of those symbols as a contiguous substring?

The value is known for $n \le 5$, where $s(n) = 1! + 2! + \cdots + n!$, and is open for $n > 5$.
-/
@[category research open, question value, AMS 5]
theorem superpermutation_problem (n : ℕ) :
    superpermutationLength n = superpermutation_problem.answer n := by
  sorry

/-- The concatenation of all permutations of `n` symbols is a superpermutation. -/
@[category API, AMS 5]
theorem isSuperpermutation_flatten_permutations (n : ℕ) :
    IsSuperpermutation n (List.finRange n).permutations.flatten := by
  intro p hp
  exact List.infix_of_mem_flatten (List.mem_permutations.mpr hp)

@[category API, AMS 5]
theorem superpermutationLength_le {n l : ℕ} {w : List (Fin n)} (hw : w.length = l)
    (h : IsSuperpermutation n w) : superpermutationLength n ≤ l :=
  Nat.sInf_le ⟨w, hw, h⟩

@[category API, AMS 5]
theorem le_superpermutationLength {n l : ℕ}
    (h : ∀ w : List (Fin n), IsSuperpermutation n w → l ≤ w.length) :
    l ≤ superpermutationLength n := by
  apply le_csInf
  · exact ⟨_, ⟨_, rfl, isSuperpermutation_flatten_permutations n⟩⟩
  · rintro m ⟨w, rfl, hw⟩
    exact h w hw

/-! ### Small cases -/

/-- The one-symbol word $1$. -/
def word1 : List (Fin 1) := [0]

/-- The word $121$. -/
def word2 : List (Fin 2) := [0, 1, 0]

/-- The word $123121321$. -/
def word3 : List (Fin 3) := [0, 1, 2, 0, 1, 0, 2, 1, 0]

/-- $1$ is a superpermutation on one symbol. -/
@[category test, AMS 5]
theorem isSuperpermutation_word1 : IsSuperpermutation 1 word1 := by
  intro p hp
  have hlen : p.length = 1 := by simpa using hp.length_eq
  match p, hlen with
  | [a], _ =>
    fin_cases a
    exact ⟨[], [], rfl⟩

/-- $121$ is a superpermutation on two symbols. -/
@[category test, AMS 5]
theorem isSuperpermutation_word2 : IsSuperpermutation 2 word2 := by
  intro p hp
  have hlen : p.length = 2 := by simpa using hp.length_eq
  have hnd : p.Nodup := hp.nodup_iff.mpr (List.nodup_finRange 2)
  match p, hlen with
  | [a, b], _ =>
    fin_cases a <;> fin_cases b <;> simp_all [word2]
    · exact ⟨[], [0], rfl⟩
    · exact ⟨[0], [], rfl⟩

/-- $123121321$ is a superpermutation on three symbols. -/
@[category test, AMS 5]
theorem isSuperpermutation_word3 : IsSuperpermutation 3 word3 := by
  intro p hp
  have hlen : p.length = 3 := by simpa using hp.length_eq
  have hnd : p.Nodup := hp.nodup_iff.mpr (List.nodup_finRange 3)
  match p, hlen with
  | [a, b, c], _ =>
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [word3] <;>
      first
      | exact ⟨[], _, rfl⟩
      | exact ⟨[_], _, rfl⟩
      | exact ⟨[_, _], _, rfl⟩
      | exact ⟨[_, _, _, _], _, rfl⟩
      | exact ⟨[_, _, _, _, _], _, rfl⟩
      | exact ⟨[_, _, _, _, _, _], _, rfl⟩

/-- A shortest superpermutation on one symbol has length $1$. -/
@[category test, AMS 5]
theorem superpermutationLength_one : superpermutationLength 1 = 1 := by
  refine le_antisymm (superpermutationLength_le (w := word1) rfl isSuperpermutation_word1) ?_
  apply le_superpermutationLength
  intro w hw
  have h : ([0] : List (Fin 1)) <:+: w := hw [0] (by decide)
  have := h.sublist.length_le
  simpa using this

/-- A superpermutation on two symbols has length at least $3$: it contains $12$ and $21$ as
blocks, so it has at least three entries. -/
@[category API, AMS 5]
theorem three_le_length_of_isSuperpermutation_two {w : List (Fin 2)}
    (h : IsSuperpermutation 2 w) : 3 ≤ w.length := by
  have h01 : ([0, 1] : List (Fin 2)) <:+: w := h [0, 1] (by decide)
  have h10 : ([1, 0] : List (Fin 2)) <:+: w := h [1, 0] (by decide)
  obtain ⟨s, t, hst⟩ := h01
  obtain ⟨u, v, huv⟩ := h10
  have hlen : w.length = s.length + 2 + t.length := by rw [← hst]; simp; omega
  by_contra hlt
  push Not at hlt
  have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hu : u = [] := by
    have : w.length = u.length + 2 + v.length := by rw [← huv]; simp; omega
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hv : v = [] := by
    have : w.length = u.length + 2 + v.length := by rw [← huv]; simp; omega
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hs ht hu hv
  simp only [List.nil_append, List.append_nil] at hst huv
  rw [← hst] at huv
  exact absurd huv (by decide)

/-- A shortest superpermutation on two symbols has length $3$. -/
@[category test, AMS 5]
theorem superpermutationLength_two : superpermutationLength 2 = 3 :=
  le_antisymm (superpermutationLength_le (w := word2) rfl isSuperpermutation_word2)
    (le_superpermutationLength fun _ h => three_le_length_of_isSuperpermutation_two h)

/-- A shortest superpermutation on three symbols has length at most $9$. -/
@[category test, AMS 5]
theorem superpermutationLength_three_le : superpermutationLength 3 ≤ 9 :=
  superpermutationLength_le (w := word3) rfl isSuperpermutation_word3

/-- A shortest superpermutation on three symbols has length at least $3$. -/
@[category test, AMS 5]
theorem three_le_superpermutationLength_three : 3 ≤ superpermutationLength 3 := by
  apply le_superpermutationLength
  intro w hw
  have h : ([0, 1, 2] : List (Fin 3)) <:+: w := hw [0, 1, 2] (by decide)
  have := h.sublist.length_le
  simpa using this

end Superpermutations
