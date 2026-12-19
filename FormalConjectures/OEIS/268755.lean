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
# The working set sequence

Start with $a(1)=0$. If $a(n)$ has appeared before, let $m<n$ be its most recent previous
index. Then $a(n+1)$ counts the distinct values among $a(m),\ldots,a(n)$. A first occurrence
gives $a(n+1)=0$. We extend the sequence by $a(0)=0$.

*References:*
- [A268755](https://oeis.org/A268755)
- [A181391](https://oeis.org/A181391) gives the original Van Eck sequence.
-/

@[expose] public section

namespace OeisA268755

/-- The current term and the earlier terms in reverse chronological order. -/
structure State where
  current : ℕ
  earlier : List ℕ

/-- Stop at the most recent match. Its value is already counted by including `current`. -/
def nextTerm (current : ℕ) (earlier : List ℕ) : ℕ :=
  if current ∈ earlier then
    (current :: earlier.takeWhile (· != current)).toFinset.card
  else 0

/-- The state at the official index $n+1$. -/
def state : ℕ → State
  | 0 => ⟨0, []⟩
  | n + 1 =>
      let s := state n
      ⟨nextTerm s.current s.earlier, s.current :: s.earlier⟩

/-- The working set sequence, indexed from $1$ and extended by $a(0)=0$. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => (state n).current

@[category test, AMS 5 11]
theorem a_1 : a 1 = 0 := by rfl

@[category test, AMS 5 11]
theorem a_2 : a 2 = 0 := by decide

@[category test, AMS 5 11]
theorem a_3 : a 3 = 1 := by decide

@[category test, AMS 5 11]
theorem a_4 : a 4 = 0 := by decide

@[category test, AMS 5 11]
theorem a_5 : a 5 = 2 := by decide

@[category test, AMS 5 11]
theorem a_6 : a 6 = 0 := by decide

@[category test, AMS 5 11]
theorem a_7 : a 7 = 2 := by decide

@[category test, AMS 5 11]
theorem a_8 : a 8 = 2 := by decide

@[category test, AMS 5 11]
theorem a_9 : a 9 = 1 := by decide

/-- The interval from index $3$ to index $9$ has distinct values $0,1,2$. -/
@[category test, AMS 5 11]
theorem a_10 : a 10 = 3 := by decide +kernel

/-- The extension at zero lies outside the stored history. -/
@[category API, AMS 5 11]
theorem earlier_length (n : ℕ) : (state n).earlier.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [state, ih]

/-- A value absent from the history gives zero. -/
@[category API, AMS 5 11]
theorem next_term_new {x : ℕ} {xs : List ℕ} (h : x ∉ xs) : nextTerm x xs = 0 := by
  simp [nextTerm, h]

/-- The more distant occurrence of $2$ and the older value $3$ do not contribute. -/
@[category test, AMS 5 11]
theorem next_term_most_recent : nextTerm 2 [1, 2, 3, 2] = 2 := by decide

/--
"Conjecture: every pair of nonnegative integers (x,y) other than (1,1) appear as consecutive
entries (a(i) = x, a(i+1) = y, for some i)."
— László Kozma, August 9, 2016, [A268755](https://oeis.org/A268755).
-/
@[category research open, AMS 5 11]
theorem consecutive_pairs :
    ∀ x y : ℕ, (x, y) ≠ (1, 1) → ∃ i ≥ 1, a i = x ∧ a (i + 1) = y := by
  sorry

end OeisA268755
