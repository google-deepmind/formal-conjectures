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
# How many deviations are needed?

Problem 11 of Randomstrasse 101 asks for the sharp normalized discrepancy of square
sign matrices, with the supremum taken over all positive dimensions.

*References:*
- [Randomstrasse 101, Problems 10–14](https://randomstrasse101.math.ethz.ch/posts/HowManyDeviations/).
- [Bandeira et al., *Randomstrasse101: Open Problems of 2024*](https://arxiv.org/abs/2504.20539).
-/

@[expose] public section

namespace SignMatrixDiscrepancy

/-- The discrepancy of a square sign matrix. Booleans encode signs in both the
matrix and the coloring, so their product is $+1$ exactly when the bits agree. -/
def discrepancy {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun x : Fin n → Bool =>
    Finset.univ.sup fun i => (∑ j, if A i j = x j then (1 : ℤ) else -1).natAbs

def sign_matrix_discrepancy.answer : ℝ := sorry

/-- **Randomstrasse 101, Problem 11.** What is the supremum of
$\mathrm{disc}(A)/\sqrt n$ over all positive $n$ and all $n\times n$ sign matrices? -/
@[category research open, question value, AMS 5]
theorem sign_matrix_discrepancy :
    IsLUB {r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (A : Matrix (Fin n) (Fin n) Bool),
      r = (discrepancy A : ℝ) / Real.sqrt n} sign_matrix_discrepancy.answer := by
  sorry

/-- The two-by-two Hadamard sign matrix in the original problem has discrepancy two. -/
@[category test, AMS 5]
theorem sign_matrix_discrepancy.test.hadamard_two :
    discrepancy (fun (i j : Fin 2) => !(i = 1 && j = 1)) = 2 := by decide

end SignMatrixDiscrepancy
