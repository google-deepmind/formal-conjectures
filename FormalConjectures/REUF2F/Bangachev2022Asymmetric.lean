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
# On the Asymmetric Generalizations of Two Extremal Questions on Friends-and-Strangers Graphs

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Kiril Bangachev.
Origin: [University of Minnesota Duluth REU 2021](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: K. Bangachev, *On the asymmetric generalizations of two extremal questions on
friends-and-strangers graphs*, European J. Combin. **104** (2022), 103529; arXiv:2107.06789.
-/

@[expose] public section

namespace REUF2F.Bangachev2022Asymmetric
/-- The friends-and-strangers graph: configurations are bijections, and swaps are allowed along
an edge of `X` exactly when the two occupants are adjacent in `Y` (Definition 1.1). -/
def friendsStrangers {n : ℕ} (X Y : SimpleGraph (Fin n)) :
    SimpleGraph (Equiv.Perm (Fin n)) :=
  SimpleGraph.fromRel fun σ τ ↦
    ∃ a b, X.Adj a b ∧ Y.Adj (σ a) (σ b) ∧ τ = (Equiv.swap a b).trans σ

open scoped Classical in
/-- **Conjecture 8.1** (arXiv v1, p. 26). The asymmetric minimum-degree bound ensures
connectivity without requiring both minimum degrees to exceed `n / 2`.

Zhao et al. (2025) prove a restricted case. -/
@[category research open, AMS 5]
theorem conjecture_8_1 {n : ℕ} (X Y : SimpleGraph (Fin n))
    (hX : X.Connected) (hY : Y.Connected)
    (hdegree : 3 * n ≤ 2 * min X.minDegree Y.minDegree +
      3 * max X.minDegree Y.minDegree) :
    (friendsStrangers X Y).Connected := by
  sorry

end REUF2F.Bangachev2022Asymmetric
