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
# Erdős Problem 936

*References:*
- [erdosproblems.com/936](https://www.erdosproblems.com/936)
- [Cr20] P. A. CrowdMath, *Applications of the abc conjecture to powerful numbers*,
  [arXiv:2005.07321](https://arxiv.org/abs/2005.07321) (2020).
- [CuPa16] D. Cushing and J. E. Pascoe, *Powerful numbers and the ABC-conjecture*,
  [arXiv:1611.01192](https://arxiv.org/abs/1611.01192) (2016).
- [Ke26] S. Kearney, [Erdős 936 in Lean](https://github.com/steven-khimba/open-math-agents/releases/tag/erdos936-v1.0.0)
  (2026).
-/

@[expose] public section

open Filter Nat

namespace Erdos936

/--
The predicate that `a n` is only powerful for finitely many `n`.
-/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)

/--
Is $2^n + 1$ powerful for finitely many $n$?

Yes. CrowdMath [Cr20, Theorem 2.3] proved this assuming the abc conjecture.
Kearney [Ke26] and the linked formal proof give independent Lean proofs
using the formalized abc theorem.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000095&version=1"]
theorem erdos_936.variants.two_pow_add_one :
   EventuallyNotPowerful (2 ^ · + 1) := by
  sorry

/--
Is $2^n - 1$ powerful for finitely many $n$?

Yes. Kearney [Ke26] and the linked formal proof give independent Lean proofs
using the formalized abc theorem.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000095&version=1"]
theorem erdos_936.variants.two_pow_sub_one :
   EventuallyNotPowerful (2 ^ · - 1) := by
  sorry

/--
Is $n! + 1$ powerful for finitely many $n$?

Yes. Cushing and Pascoe [CuPa16, Theorem 4.1] proved this assuming the abc conjecture.
Kearney [Ke26] and the linked formal proof give independent Lean proofs
using the formalized abc theorem.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000095&version=1"]
theorem erdos_936.variants.factorial_add_one :
   EventuallyNotPowerful (·! + 1) := by
  sorry

/--
Is $n! - 1$ powerful for finitely many $n$?

Yes. Cushing and Pascoe [CuPa16, Theorem 4.1] proved this assuming the abc conjecture.
Kearney [Ke26] and the linked formal proof give independent Lean proofs
using the formalized abc theorem.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000095&version=1"]
theorem erdos_936.variants.factorial_sub_one :
   EventuallyNotPowerful (·! - 1) := by
  sorry

end Erdos936
