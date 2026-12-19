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
# Mian–Chowla sequence

The Mian–Chowla sequence is the greedy Sidon sequence: $a(1) = 1$, and $a(n)$ is the smallest
integer larger than $a(n-1)$ such that the pairwise sums $a(i) + a(j)$ with $1 \le i \le j \le n$
are all distinct.

We index the sequence from $0$, so that $a(0) = 1$ is the first term; the OEIS entry lists its
terms starting at $n = 1$.

*References:*
- [A005282](https://oeis.org/A005282)
-/

@[expose] public section

namespace OeisA5282

/-- The unordered pairwise sums of a list: the sum of the entries at positions `i ≤ j`. -/
def sumList (l : List ℕ) : List ℕ :=
  l.zipIdx.flatMap fun p => (l.drop p.2).map fun y => p.1 + y

/-- A candidate extension of `l`: a positive number larger than every element of `l` that keeps
the pairwise sums distinct. -/
def goodExt (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m) && l.all (fun x => decide (x < m)) &&
    decide ((sumList (l ++ [m])).Nodup)

/-- The smallest extension of `l`, searching up to a generous bound. -/
def nextTerm (l : List ℕ) : ℕ :=
  ((List.range (2 * (l.foldr max 0) ^ 3 + 100)).filter fun m => goodExt l m).headD 0

/-- The first `n` terms of the Mian–Chowla sequence. -/
def prefixes : ℕ → List ℕ
  | 0 => []
  | n + 1 => let l := prefixes n; l ++ [nextTerm l]

/-- The Mian–Chowla sequence, indexed from `0`. -/
def a (n : ℕ) : ℕ := ((prefixes (n + 1))[n]?).getD 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by native_decide

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by native_decide

@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by native_decide

@[category test, AMS 11]
theorem a_3 : a 3 = 8 := by native_decide

@[category test, AMS 11]
theorem a_4 : a 4 = 13 := by native_decide

@[category test, AMS 11]
theorem a_5 : a 5 = 21 := by native_decide

/--
"Conjecture: a(n) ~ n^3 / log(n)^2."
- [A005282]
-/
@[category research open, AMS 11]
theorem conjecture :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => ((n : ℝ) + 1) ^ 3 / (Real.log ((n : ℝ) + 1)) ^ 2) := by
  sorry

end OeisA5282
