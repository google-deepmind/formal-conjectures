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
# Seelmann's sequence

Seelmann's sequence $a(n)$ starts with $a(1) = 1$; thereafter $a(n + 1) = \lceil a(n) / 2 \rceil$
unless this value has already appeared in $\{a(1), \dots, a(n)\}$, in which case
$a(n + 1) = 3 a(n)$. More generally, for an integer multiplier $M > 1$, the generalized Seelmann
sequence replaces $3 a(n)$ with $M a(n)$.

*References:*
- [A268642](https://oeis.org/A268642)
- David Seelmann, "Proving a sequence of integers reaches every integer,"
  [Reddit post](https://www.reddit.com/r/math/comments/44vvkb/), Jan 09 2016.
-/

@[expose] public section

namespace OeisA268642

/-- Reversed prefix $[a_M(n), \dots, a_M(1)]$ of the generalized Seelmann sequence with
multiplier $M$ (and `[]` at $n = 0$). -/
def seelmannPrefixRev (M : ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 =>
    let l := seelmannPrefixRev M (n + 1)
    let x := l.headD 1
    (if (x + 1) / 2 ∈ l then M * x else (x + 1) / 2) :: l

/-- The $n$-th term $a_M(n)$ of the generalized Seelmann sequence with multiplier $M$,
$1$-indexed for $n \ge 1$ (with $a_M(0) = 0$). -/
def seelmannSeq (M n : ℕ) : ℕ :=
  (seelmannPrefixRev M n).headD 0

/-- The $n$-th term $a(n)$ of Seelmann's sequence ($1$-indexed for $n \ge 1$, with $a(0) = 0$). -/
def a (n : ℕ) : ℕ :=
  seelmannSeq 3 n

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 6 := by rfl

@[category test, AMS 11]
theorem a_5 : a 5 = 18 := by rfl

@[category test, AMS 11]
theorem a_6 : a 6 = 9 := by rfl

@[category test, AMS 11]
theorem a_7 : a 7 = 5 := by rfl

@[category test, AMS 11]
theorem a_8 : a 8 = 15 := by rfl

/--
"It is conjectured that this is a permutation of the positive integers..."
- [A268642](https://oeis.org/A268642)
-/
@[category research open, AMS 11]
theorem conjecture : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

/--
"It is conjectured that this is a permutation of the positive integers, along with any Seelmann
sequence in which $a(n+1) = M \cdot a(n)$ if the divide by $2$ rule cannot be applied, for any
integer $M > 1$ and not of the form $M = 2^N$."
- Charlie Neder, Feb 06 2019, [A268642](https://oeis.org/A268642)
-/
@[category research open, AMS 11]
theorem conjecture.variants.general (M : ℕ) (hM : 1 < M) (hpow : ∀ N : ℕ, M ≠ 2 ^ N) :
    Set.BijOn (seelmannSeq M) (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OeisA268642
