/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 66

*References:*
- [erdosproblems.com/66](https://www.erdosproblems.com/66)
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*.
  Ann. Discrete Math. (1980), 89–115.
-/

@[expose] public section

namespace Erdos66

open Filter AdditiveCombinatorics
open scoped Topology

/--
Is there a set $A \subseteq \mathbb{N}$ such that
$$\lim_{n\to \infty}\frac{1_A\ast 1_A(n)}{\log n}$$
exists and is $\ne 0$?
-/
@[category research open, question, AMS 11]
theorem erdos_66 : ∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
    Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Erdős [Er80] asked whether there is a set $A\subseteq\mathbb{N}$ such that
$$\lim_{n\to\infty}\frac{1_A\ast 1_A(n)}{\log n}=1.$$

The answer is yes. Take $c=1$ in Chengyi Fang's `prescribed_sumRep` and forget the
additional conditions that $A$ is infinite and contains only positive integers.
See [the archived proof](https://doi.org/10.5281/zenodo.25121854).
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/FormalConjectures/ErdosProblems/66.lean#L44-L49"]
theorem erdos_66.variants.limit_one :
    ∃ A : Set ℕ, Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 1) := by
  sorry

/-- A set attaining limit one also witnesses the nonzero limit question. -/
@[category test, AMS 11]
theorem erdos_66_of_limit_one (h : type_of% erdos_66.variants.limit_one) : type_of% erdos_66 := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, 1, one_ne_zero, hA⟩

-- TODO: Formalize the discrepancy bounds of Erdős–Sárközy and Horváth.

end Erdos66
