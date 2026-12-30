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
# Hamiltonicity of zero-symmetric graphs

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Zero-symmetric_graph)
-/

@[expose] public section

open SimpleGraph

namespace ZeroSymmetricGraph

/-- A finite graph is *zero-symmetric* if it is connected, every vertex has degree $3$, and for
any two vertices $u$ and $v$ there is exactly one automorphism that maps $u$ to $v$. -/
def IsZeroSymmetric {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ G.IsRegularOfDegree 3 ∧ ∀ u v : V, ∃! φ : G ≃g G, φ u = v

/-- Does every finite zero-symmetric graph have a Hamiltonian cycle? -/
@[category research open, question, AMS 5]
theorem zero_symmetric_hamiltonian :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsZeroSymmetric G → G.IsHamiltonian := by
  sorry

end ZeroSymmetricGraph
