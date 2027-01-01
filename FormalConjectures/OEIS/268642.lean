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

Seelmann's sequence starts with $a(1) = 1$, and for each $n \ge 1$,
$$
a(n + 1) =
\begin{cases}
  \lceil a(n) / 2 \rceil & \text{if } \lceil a(n) / 2 \rceil \notin \{a(1), \dots, a(n)\}, \\
  3 a(n) & \text{otherwise.}
\end{cases}
$$
More generally, for a multiplier $M \in \mathbb{N}$, the generalized Seelmann sequence replaces
$3 a(n)$ by $M a(n)$. We use the official one-based indexing and extend the sequence by $a(0) = 0$.

*References:*
- [OEIS A268642](https://oeis.org/A268642)
- [Official initial terms](https://oeis.org/A268642/b268642.txt)
- D. Seelmann, [Proving a sequence of integers reaches every integer](https://www.reddit.com/r/math/comments/44vvkb/proving_a_sequence_of_integers_reaches_every/),
  Reddit post, Jan 2016.
-/

@[expose] public section

namespace OeisA268642

/-- Advance `(current, seen)` by one step of the generalized Seelmann sequence with multiplier
$M$: choose $\lceil \text{current} / 2 \rceil$ if it does not appear in `seen`, and otherwise
choose $M \cdot \text{current}$. -/
def seelmannStep (M : ℕ) (p : ℕ × List ℕ) : ℕ × List ℕ :=
  let next := if (p.1 + 1) / 2 ∉ p.2 then (p.1 + 1) / 2 else M * p.1
  (next, next :: p.2)

/-- The generalized Seelmann sequence with multiplier $M$, extended by $0$ at index $0$. -/
def seelmann (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ((seelmannStep M)^[n] (1, [1])).1

/-- Seelmann's sequence (multiplier $M = 3$), extended by $a(0) = 0$. -/
def a (n : ℕ) : ℕ :=
  seelmann 3 n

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

@[category test, AMS 11]
theorem a_9 : a 9 = 8 := by rfl

@[category test, AMS 11]
theorem a_10 : a 10 = 4 := by rfl

/--
From [OEIS A268642](https://oeis.org/A268642):
"It is conjectured that this is a permutation of the positive integers, along with any Seelmann
sequence in which $a(n+1) = M \cdot a(n)$ if the divide by $2$ rule cannot be applied, for any
integer $M > 1$ and not of the form $M = 2^N$."
-/
@[category research open, AMS 11]
theorem is_permutation : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

/--
Generalized Seelmann sequence conjecture from [OEIS A268642](https://oeis.org/A268642):
"It is conjectured that this is a permutation of the positive integers, along with any Seelmann
sequence in which $a(n+1) = M \cdot a(n)$ if the divide by $2$ rule cannot be applied, for any
integer $M > 1$ and not of the form $M = 2^N$."
-/
@[category research open, AMS 11]
theorem is_permutation.variants.general (M : ℕ) (hM : 1 < M) (hpow : ∀ N : ℕ, M ≠ 2 ^ N) :
    Set.BijOn (seelmann M) (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OeisA268642
