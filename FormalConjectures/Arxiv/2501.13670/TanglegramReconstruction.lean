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
# The tanglegram reconstruction problem

Stephan Wagner and László Székely (2017) asked whether every sufficiently large tanglegram
can be reconstructed from the multiset of subtanglegrams formed by deleting a single
matched leaf pair. This is known when at least one of the trees is a caterpillar, by
Theorem 1.1 of Clifton et al. The general question remains open.

*References:*
- [Clifton, Czabarka, Liu, Loeb, Okur, Székely and Wicke, *Reconstruction of caterpillar
  tanglegrams*](https://arxiv.org/abs/2501.13670), §§1, 2 and 8 (2025).
- [Published version](https://doi.org/10.1016/j.dam.2025.09.022) (2026).
-/

@[expose] public section

namespace TanglegramReconstruction

/-- Is every sufficiently large tanglegram determined up to isomorphism by its multideck
of induced subtanglegrams formed by deleting one matched leaf pair?
The threshold $N \geq 2$ ensures that every card has at least one leaf. -/
@[category research open, question, AMS 5 92]
theorem reconstruction :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ T U : Tanglegram (Fin n),
      T.HasSameMultideck U → T.Isomorphic U := by
  sorry

end TanglegramReconstruction
