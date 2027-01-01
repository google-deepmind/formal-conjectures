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
# Line Complexity Asymptotics of Polynomial Cellular Automata

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Bertrand Stone.
Origin: [MIT UROP+ 2015](https://math.mit.edu/research/undergraduate/urop-plus/papers.html).
Reference: B. Stone, *Line Complexity Asymptotics of Polynomial Cellular Automata*,
arXiv:1604.02753v2.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Stone2018Line
open Polynomial

/-- The number of distinct length-`k` blocks occurring in any row of the integer-indexed
automaton with initial state `1` and transition rule `T` (Sections 1-2). -/
def lineComplexity (T : Polynomial (ZMod 2)) (k : ℕ) : ℕ :=
  Nat.card { b : Fin k → ZMod 2 //
    ∃ t : ℕ, ∃ j : ℤ,
      ∀ i : Fin k, b i = (T ^ t).toLaurent.coeff (j + (i.val : ℤ)) }

/-- **Unnumbered conjecture** (Section 9, p. 30). The rule `1 + x + x ^ 3 + x ^ 4` satisfies
both order-four line-complexity recursions of Theorem 5 with a common constant. -/
@[category research open, AMS 37 68]
theorem section_9_recurrence_conjecture :
    let a := fun k : ℕ ↦
      (lineComplexity (1 + X + X ^ 3 + X ^ 4 : Polynomial (ZMod 2)) k : ℤ)
    ∃ C : ℤ, ∀ᶠ k : ℕ in Filter.atTop,
      a (2 * k) = 2 * a k + 2 * a (k + 2) + C ∧
      a (2 * k + 1) = a k + a (k + 1) + a (k + 2) + a (k + 3) + C := by
  sorry

end REUF2F.Stone2018Line
