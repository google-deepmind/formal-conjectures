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
# Counting decimal occurrences in earlier terms

Set $a(0)=0$. To obtain $a(n+1)$, concatenate the decimal numerals of the terms at
indices strictly below $n$. Count nonoverlapping occurrences of the numeral for $a(n)$
in this string from left to right. A match may cross a term boundary.

*References:*
- [A276457](https://oeis.org/A276457)
- [Official term table](https://oeis.org/A276457/b276457.txt)
-/

@[expose] public section

namespace OeisA276457

/-- Decimal digits in reading order, including a single digit for zero. -/
def decimal (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits 10 n).reverse

/-- Count disjoint matches from the left. After a match, skip its remaining digits. -/
def countMatches (needle text : List ℕ) : ℕ :=
  if needle.isEmpty then 0 else scan text 0
where
  scan : List ℕ → ℕ → ℕ
    | [], _ => 0
    | _ :: ds, k + 1 => scan ds k
    | d :: ds, 0 =>
        if needle.isPrefixOf (d :: ds) then
          1 + scan ds needle.tail.length
        else scan ds 0

/-- The current term and the decimal digits of all strictly earlier terms. -/
structure State where
  current : ℕ
  history : List ℕ

/-- Count occurrences before appending the numeral for the current term. -/
def state : ℕ → State
  | 0 => ⟨0, []⟩
  | n + 1 =>
      let s := state n
      let digits := decimal s.current
      ⟨countMatches digits s.history, s.history ++ digits⟩

/-- The decimal occurrence sequence, indexed from $0$. -/
def a (n : ℕ) : ℕ := (state n).current

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_20 : a 20 = 10 := by decide +kernel

/-- The digits of $a(2)=1$ and $a(3)=0$ form the only earlier occurrence of $10$. -/
@[category test, AMS 11]
theorem a_21 : a 21 = 1 := by decide +kernel

/-- Each step appends the current numeral exactly once, without a separator. -/
@[category API, AMS 11]
theorem history_succ (n : ℕ) :
    (state (n + 1)).history = (state n).history ++ decimal (a n) := by
  rfl

@[category test, AMS 11]
theorem decimal_zero : decimal 0 = [0] := by rfl

/-- The reversed digits of $10$ do not match. -/
@[category test, AMS 11]
theorem reversed_digits : countMatches (decimal 10) [0, 1] = 0 := by decide +kernel

/-- Overlapping copies of $11$ in $111$ count only once. -/
@[category test, AMS 11]
theorem overlapping_matches : countMatches [1, 1] [1, 1, 1] = 1 := by decide

/-- Adjacent copies of $11$ in $1111$ count separately. -/
@[category test, AMS 11]
theorem adjacent_matches : countMatches [1, 1] [1, 1, 1, 1] = 2 := by decide

/--
"Question: will every natural number eventually appear in the sequence?"
— [A276457](https://oeis.org/A276457).
-/
@[category research open, question, AMS 11]
theorem every_natural_occurs : Function.Surjective a := by
  sorry

end OeisA276457
