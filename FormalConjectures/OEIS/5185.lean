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
# Hofstadter Q-sequence

The Hofstadter Q-sequence is defined by $Q(1) = Q(2) = 1$ and
$$Q(n) = Q(n - Q(n-1)) + Q(n - Q(n-2))$$
for $n > 2$. The recurrence is only meaningful when the two indices
$n - Q(n-1)$ and $n - Q(n-2)$ are positive and already defined. It is an open
problem whether the sequence is defined for all positive integers.

*References:*
- [A005185](https://oeis.org/A005185)
- D. R. Hofstadter, *Gödel, Escher, Bach: An Eternal Golden Braid*, Basic Books, 1979.
-/

@[expose] public section

namespace OeisA5185

/-- Return the `n`-th element of a list, if it exists. -/
def listGet? : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/--
`qPrefix n` is the list of the first `n` terms of the Hofstadter Q-sequence,
provided all terms up to `n` can be computed. If the recurrence ever attempts
to use an invalid index, it returns `none`.
-/
def qPrefix : ℕ → Option (List ℕ)
  | 0 => some []
  | n + 1 =>
      match qPrefix n with
      | none => none
      | some xs =>
          let m := n + 1
          if m ≤ 2 then
            some (xs ++ [1])
          else
            match listGet? xs (m - 2), listGet? xs (m - 3) with
            | some x, some y =>
                if 0 < x ∧ x < m ∧ 0 < y ∧ y < m then
                  match listGet? xs (m - x - 1), listGet? xs (m - y - 1) with
                  | some u, some v => some (xs ++ [u + v])
                  | _, _ => none
                else
                  none
            | _, _ => none

/--
The partial Hofstadter Q-sequence. `a n = some v` means that $Q(n)$ is defined
and equals `v`; `a n = none` means that the recurrence has failed at or before
index `n`.
-/
def a (n : ℕ) : Option ℕ :=
  match qPrefix n with
  | some xs => listGet? xs (n - 1)
  | none => none

/--
The recurrence is well-defined at index `n` when both $Q(n-1)$ and $Q(n-2)$
are defined and are strictly smaller than `n`.
-/
def WellDefinedAt (n : ℕ) : Prop :=
  ∃ x y, a (n - 1) = some x ∧ a (n - 2) = some y ∧ x < n ∧ y < n

@[category test, AMS 11]
theorem a_1 : a 1 = some 1 := by
  decide

@[category test, AMS 11]
theorem a_2 : a 2 = some 1 := by
  decide

@[category test, AMS 11]
theorem a_3 : a 3 = some 2 := by
  decide

@[category test, AMS 11]
theorem a_4 : a 4 = some 3 := by
  decide

@[category test, AMS 11]
theorem a_5 : a 5 = some 3 := by
  decide

/--
The Hofstadter Q-sequence is well-defined for all positive integers; equivalently,
for every $n \ge 3$, $Q(n-1) < n$ and $Q(n-2) < n$.

OEIS comment: "In fact it is not even known if this sequence is defined for all
positive n."
-/
@[category research open, AMS 11]
theorem conjecture : ∀ n : ℕ, 3 ≤ n → WellDefinedAt n := by
  sorry

end OeisA5185
