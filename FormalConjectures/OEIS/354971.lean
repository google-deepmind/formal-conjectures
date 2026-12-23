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
# Tolunsky's occurrence-counting sequence

Begin with $a(1)=1$ and $a(2)=0$. For $n\ge 2$, look back $a(n)$ places from the current
term. The next term counts the occurrences of $a(n-a(n))$ among $a(1),\ldots,a(n)$.
We extend the sequence by $a(0)=0$.

*References:*
- [A354971](https://oeis.org/A354971)
- [Official term table](https://oeis.org/A354971/b354971.txt)
-/

@[expose] public section

namespace OeisA354971

/-- The current term gives a valid index in the reversed prefix starting with that term. -/
structure State where
  current : ℕ
  earlier : List ℕ
  valid : current < (current :: earlier).length

/-- Count all matches in the prefix. The count is a valid index in the extended prefix. -/
def step (s : State) : State :=
  let xs := s.current :: s.earlier
  let value := xs[s.current]'(s.valid)
  ⟨xs.count value, xs, Nat.lt_succ_of_le (List.count_le_length (l := xs) (a := value))⟩

/-- The state at index $n+2$, starting from the two prescribed terms. -/
def state : ℕ → State
  | 0 => ⟨0, [1], by decide⟩
  | n + 1 => step (state n)

/-- The one-based sequence, with $a(0)=0$ outside the recurrence. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => (state n).current

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 3 := by decide

@[category test, AMS 11]
theorem a_8 : a 8 = 5 := by decide +kernel

/-- The term five places before $a(8)$ is $a(3)=1$, with five occurrences so far. -/
@[category test, AMS 11]
theorem a_9 : a 9 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 5 := by decide +kernel

/-- At index $n+2$, the stored history contains the $n+1$ preceding terms. -/
@[category API, AMS 11]
theorem earlier_length (n : ℕ) : (state n).earlier.length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [state, step, ih]

/-- Four fives occur between a three and a one. -/
@[category test, AMS 11]
theorem four_fives :
    a 16 = 3 ∧ a 17 = 5 ∧ a 18 = 5 ∧ a 19 = 5 ∧ a 20 = 5 ∧ a 21 = 1 := by
  decide +kernel

/-- Some block of $r$ consecutive official terms has a single value. -/
def HasRun (r : ℕ) : Prop :=
  ∃ i ≥ 1, ∀ k < r, a (i + k) = a i

/--
"Conjecture: The longest run of same, consecutive a(n) is 4 terms."
— [A354971](https://oeis.org/A354971).
-/
@[category research open, AMS 11]
theorem longest_run : HasRun 4 ∧ ¬HasRun 5 := by
  sorry

end OeisA354971
