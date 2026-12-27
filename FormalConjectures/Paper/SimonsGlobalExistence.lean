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
# Simon's almost-everywhere global existence conjecture for Newtonian gravity

Problem 1A in Simon's list asks whether the initial conditions for which Newtonian
gravitating particles fail to have a global solution form a Lebesgue null set.
The gravitational constant is normalized to $1$.

The conjecture is known for at most four bodies. A recent preprint reports a formal proof for
five bodies; the general problem remains open.

## References
* B. Simon, *Fifteen problems in mathematical physics*, Perspectives in Mathematics (1984),
  pp. 423–454, [Problem 1A](https://math.caltech.edu/SimonPapers/R27.pdf#page=2).
* M. Quaschner, *A general improbability result for non-collision singularities as subsystems
  with at most four particles*, [arXiv:2609.00876](https://arxiv.org/abs/2609.00876).
* T. Tanaka, *Almost-everywhere global classical motion for five Newtonian bodies*,
  [Hexagon:2612.03496v1](https://hexagonmath.org/2612.03496v1).
-/

@[expose] public section

open MeasureTheory NewtonianGravity

namespace SimonsGlobalExistence

/-- For any positive masses, Lebesgue almost every initial position and velocity admits a
collision-free classical solution of Newton's gravitational equations for all real times. -/
@[category research open, AMS 34 37 70]
theorem almost_everywhere_global (n : ℕ) (hn : 0 < n) (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : Configuration (Fin n) × Configuration (Fin n),
      ∃ q v : ℝ → Configuration (Fin n),
        q 0 = z.1 ∧ v 0 = z.2 ∧ IsGlobalSolution m q v := by
  sorry

end SimonsGlobalExistence
