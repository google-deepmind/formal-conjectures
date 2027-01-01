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
# Even numbers $n$ such that $n$ divides $\binom{n}{\lfloor n/2 \rfloor}$

A67348 lists the even numbers $n$ such that $n \mid \binom{n}{\lfloor n/2 \rfloor}$:
$2, 12, 30, 56, 84, 90, 132, \dots$

*References:*
- [A67348](https://oeis.org/A067348)
- [A384](https://oeis.org/A000384) (hexagonal numbers $k(2k-1)$)
-/

@[expose] public section

namespace OeisA67348

/-- $n$ is even and $n \mid \binom{n}{\lfloor n/2 \rfloor}$. -/
def A (n : ℕ) : Prop :=
  Even n ∧ n ∣ n.choose (n / 2)

instance : DecidablePred A := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The $k$-th hexagonal number $k(2k-1)$ (A384). -/
def hex (k : ℕ) : ℕ := k * (2 * k - 1)

@[category test, AMS 11]
theorem a_2 : A 2 := by decide

@[category test, AMS 11]
theorem a_12 : A 12 := by decide

@[category test, AMS 11]
theorem a_30 : A 30 := by
  refine ⟨by decide, ?_⟩
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide

@[category test, AMS 11]
theorem not_a_4 : ¬ A 4 := by decide

@[category test, AMS 11]
theorem not_a_6 : ¬ A 6 := by decide

/-- $k = 8$ is one of the listed exceptions: $2 \cdot 8 \cdot 15 = 240$ is not a term. -/
@[category test, AMS 11]
theorem not_a_two_mul_hex_eight : ¬ A (2 * hex 8) := by
  rintro ⟨-, h⟩
  revert h
  rw [show 2 * hex 8 = 240 by rfl, Nat.choose_eq_factorial_div_factorial (by norm_num)]
  decide +kernel

/--
"Conjecture: sequence contains most of 2*A000384(k). Exceptions are k = 8, 18, 20, 23, 35, ..."
- Ralf Stephan, Mar 15 2004

"Most" is read as: the indices $k \ge 1$ for which $2k(2k-1)$ is not a term have natural
density zero. The source lists exceptions without claiming there are finitely many.
-/
@[category research open, AMS 5 11]
theorem most_two_mul_hex_mem :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Icc 1 N).filter (fun k => ¬ A (2 * hex k))).card : ℝ) / N)
      Filter.atTop (nhds 0) := by
  sorry

end OeisA67348
