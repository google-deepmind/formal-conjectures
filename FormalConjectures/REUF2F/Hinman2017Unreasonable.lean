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
# The Unreasonable Rigidity of Ulam Sets

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Joshua Hinman, Borys Kuca, Alexander Schlesinger, and Arseniy Sheydvasser.
Origin: [Yale SUMRY 2017](https://sumry.yale.edu/past-projects).
Reference: J. Hinman, B. Kuca, A. Schlesinger, and A. Sheydvasser, *The Unreasonable Rigidity of
Ulam Sets*, arXiv:1711.00145v1 (2017).
-/

@[expose] public section

namespace REUF2F.Hinman2017Unreasonable
/-- Membership in the generalized Ulam sequence seeded by `1` and `b`: after the seeds, a number
belongs when it has exactly one ordered increasing pair of smaller Ulam summands. -/
def IsUlam (b k : ℕ) : Prop :=
  if k ≤ b then k = 1 ∨ k = b else
    ∃! p : Fin k × Fin k,
      p.1.val < p.2.val ∧ p.1.val + p.2.val = k ∧
        IsUlam b p.1.val ∧ IsUlam b p.2.val
termination_by k

/-- **Conjecture 1.1**. For every `n ≥ 4`, the interval endpoints of the complete `U(1,n)` follow
one common integer-affine family.

Intervals are the ordered nonempty maximal runs of Section 3 (cf. Sheydvasser, arXiv:1910.00109v2,
Conjecture 1.3), separated by `upper_i + 1 < lower_(i+1)`, since the printed inequalities do not
express maximality. -/
@[category research open, AMS 11]
theorem rigidity :
    ∃ m p k r : ℕ → ℤ, ∀ n ≥ (4 : ℕ),
      (∀ i : ℕ, m i * (n : ℤ) + p i ≤ k i * (n : ℤ) + r i ∧
        k i * (n : ℤ) + r i + 1 < m (i + 1) * (n : ℤ) + p (i + 1)) ∧
        Int.ofNat '' {t : ℕ | IsUlam n t} =
          ⋃ i : ℕ, Set.Icc (m i * (n : ℤ) + p i) (k i * (n : ℤ) + r i) := by
  sorry

end REUF2F.Hinman2017Unreasonable
