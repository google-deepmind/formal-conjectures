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
# The Szemerédi-Petruska conjecture for a few small values

*Reference:* [arXiv:2010.01228](https://arxiv.org/abs/2010.01228)
**The Szemerédi-Petruska conjecture for a few small values**
by *Adam S. Jobson, André E. Kézdy, Jenő Lehel*
-/

@[expose] public section

namespace Arxiv.«2010.01228»

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set `S` of vertices is a clique of the 3-uniform hypergraph `H` if every 3-element subset of
`S` is an edge of `H`. -/
def IsClique (H : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.card = 3 → T ∈ H

/-- A clique of `H` is maximum if no clique of `H` has more vertices. -/
def IsMaximumClique (H : Finset (Finset V)) (S : Finset V) : Prop :=
  IsClique H S ∧ ∀ S' : Finset V, IsClique H S' → S'.card ≤ S.card

/-- **Szemerédi-Petruska conjecture.** Let `H` be a 3-uniform hypergraph of order `n` with clique
number `k` such that the intersection of all maximum cliques of `H` is empty. Then, writing
$m = n - k$, we have $n \le \binom{m + 2}{2}$. The bound is attained. It is known that
$n \le \binom{m + 2}{2} + O(m^{5 / 3})$, and the conjecture is verified for $m \le 4$. -/
@[category research open, AMS 5]
theorem szemeredi_petruska (H : Finset (Finset V)) (hH : ∀ e ∈ H, e.card = 3) (k : ℕ)
    (hk : ∃ S, IsMaximumClique H S ∧ S.card = k)
    (hempty : ∀ v : V, ∃ S, IsMaximumClique H S ∧ v ∉ S) :
    Fintype.card V ≤ (Fintype.card V - k + 2).choose 2 := by
  sorry

end Arxiv.«2010.01228»
