/-
Copyright 2027 The Formal Conjectures Authors.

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
# Generic classification and asymptotic enumeration of dope matrices

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Ankit Bisain.
Origin: [University of Minnesota Duluth REU 2022](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: A. Bisain, *Generic classification and asymptotic enumeration of dope matrices*,
arXiv:2209.13811v1.
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace REUF2F.Bisain2024Generic
/-- The dope matrices: zero patterns of a degree-`n` complex polynomial and its derivatives at
`m` ordered distinct complex numbers (Section 1). -/
def dopeMatrices (m n : ℕ) : Set (Matrix (Fin m) (Fin (n + 1)) (Fin 2)) :=
  {M | ∃ p : Polynomial ℂ, p.degree = (n : WithBot ℕ) ∧
    ∃ z : Fin m → ℂ, Function.Injective z ∧
      ∀ i j, M i j = 1 ↔ ((Polynomial.derivative^[j.val]) p).eval (z i) = 0}

/-- **Conjecture 5.1**. The logarithm of the number of dope matrices has the proposed sharp
asymptotic throughout `1 < m ≤ (n ^ 2 + n) / 2` as `n` tends to infinity. -/
@[category research open, AMS 5]
theorem conjecture_5_1 (m n : ℕ → ℕ) (hm : ∀ t, 1 < m t)
    (hmn : ∀ t, 2 * m t ≤ n t ^ 2 + n t) (hn : Tendsto n atTop atTop) :
    (fun t ↦ Real.log ((dopeMatrices (m t) (n t)).ncard : ℝ)) ~[atTop]
      (fun t ↦ Real.log
        (((n t ^ m t * (m t * n t).choose (n t) : ℕ) : ℝ))) := by
  sorry

end REUF2F.Bisain2024Generic
