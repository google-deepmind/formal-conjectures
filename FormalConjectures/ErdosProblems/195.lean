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
# Erdős Problem 195

*References:*
- [erdosproblems.com/195](https://www.erdosproblems.com/195)
- [Ad22] Adenwalla, S., Avoiding Monotone Arithmetic Progressions in Permutations of Integers.
  arXiv:2211.04451 (2022).
- [Ge19] Geneson, Jesse, Forbidden arithmetic progressions in permutations of subsets of the
  integers. Discrete Math. (2019), 1489-1491.
-/

@[expose] public section

namespace Erdos195

def erdos_195.answer : ℕ := sorry

/--
What is the largest $k$ such that in any permutation of $\mathbb{Z}$ there must exist a
monotone $k$-term arithmetic progression $x_1 < \cdots < x_k$?

Here a permutation of $\mathbb{Z}$ is a one-sided arrangement $a_1, a_2, a_3, \ldots$ of the
integers, i.e. a bijection $\mathbb{N} \to \mathbb{Z}$, and a monotone $k$-term arithmetic
progression is a subsequence $a_{i_1}, \ldots, a_{i_k}$ with $i_1 < \cdots < i_k$ forming an
increasing or decreasing arithmetic progression.
-/
@[category research open, question value, AMS 5]
theorem erdos_195 :
    erdos_195.answer = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Geneson [Ge19] proved that k ≤ 5.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at "https://github.com/synsis/CanonLeanBridge/blob/62b6823619e7475d4cba627d9126524cdeb05f24/proofs/Erdos195_Leq5/Bridge_Erdos195_Leq5.lean"]
theorem erdos_195.variants.leq_5_bound :
    5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Adenwalla [Ad22] proved that k ≤ 4.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at "https://github.com/synsis/CanonLeanBridge/blob/a11ebe5d9d845548e7abd7ae753e3493463fb25a/proofs/Erdos195_Adenwalla/Bridge_Erdos195_Adenwalla.lean"]
theorem erdos_195.variants.leq_4_bound :
    4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

end Erdos195
