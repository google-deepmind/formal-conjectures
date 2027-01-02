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
# Solution sums in the Sum and Product puzzle with lower bound three

Alice chooses two integers $3 \le x \le y$, tells Sam their sum and Polly their product.
Sam says "I know you don't know the numbers." Polly replies "That was true, but now I do."
Sam replies "Now I do too." The sequence lists the sums consistent with this dialogue.

*References:*
- [A402556](https://oeis.org/A402556)
-/

@[expose] public section

namespace OeisA402556

/-- The smaller part of each unordered decomposition of $s$ into two parts at least three. -/
def sumParts (s : ℕ) : List ℕ := List.range' 3 (s / 2 - 2)

/-- For $3 \le x \le y$, does $xy$ have a different factor pair whose sum passes
`accept`? Try moving a factor of two first, then search all possible smaller divisors. -/
def hasAlternative (x y : ℕ) (accept : ℕ → Bool) : Bool :=
  let p := x * y
  let check (d : ℕ) :=
    decide (3 ≤ d) && decide (d * d ≤ p) && d != x && p % d == 0 && accept (d + p / d)
  check (x / 2) || check (min (y / 2) (2 * x)) ||
    (List.range' 3 (p.sqrt - 2)).reverse.any check

/-- Sam can tell that Polly is initially unable to identify the pair. -/
def phaseOne (s : ℕ) : Bool :=
  decide (6 ≤ s) && (sumParts s).all fun x => hasAlternative x (s - x) (fun _ => true)

/-- The smaller parts still possible after Polly announces that she now knows the pair.
Every other factor pair of the product must fail Sam's first test. -/
def survivors (s : ℕ) : List ℕ :=
  if phaseOne s then
    (sumParts s).filter fun x => !(hasAlternative x (s - x) phaseOne)
  else []

/-- Sam can now identify a unique pair with sum $s$. -/
def A (s : ℕ) : Prop := (survivors s).length = 1

instance (s : ℕ) : Decidable (A s) := inferInstanceAs (Decidable ((survivors s).length = 1))

@[category test, AMS 11]
theorem a_29 : A 29 := by decide +kernel

@[category test, AMS 11]
theorem a_89 : A 89 := by decide +kernel

@[category test, AMS 11]
theorem a_149 : A 149 := by decide +kernel

@[category test, AMS 11]
theorem a_179 : A 179 := by decide +kernel

@[category test, AMS 11]
theorem a_191 : A 191 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : ¬ A 5 := by decide

@[category test, AMS 11]
theorem a_6 : ¬ A 6 := by decide +kernel

/-- The two bounds select exactly one ordering, including the case of equal parts. -/
@[category API, AMS 11]
theorem mem_sum_parts {x s : ℕ} : x ∈ sumParts s ↔ 3 ≤ x ∧ x ≤ s - x := by
  rw [sumParts, List.mem_range'_1]
  omega

/-- Sam's first statement holds for $13$, but he still has four choices after Polly speaks. -/
@[category test, AMS 11]
theorem ambiguous_sum : survivors 13 = [3, 4, 5, 6] := by decide +kernel

/-- The pair for the first solution sum is $(13,16)$. -/
@[category test, AMS 11]
theorem first_pair : survivors 29 = [13] := by decide +kernel

/--
"The set of solutions is infinite." — First conjecture in [A402556](https://oeis.org/A402556).

Sam's final statement makes each solution unique for its sum.
-/
@[category research open, AMS 11]
theorem infinitely_many_solution_sums : {s : ℕ | A s}.Infinite := by
  sorry

end OeisA402556
