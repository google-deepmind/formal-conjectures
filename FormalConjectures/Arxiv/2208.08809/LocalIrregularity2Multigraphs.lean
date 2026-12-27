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
# On decomposing multigraphs into locally irregular submultigraphs

*Reference:* [arXiv:2208.08809](https://arxiv.org/abs/2208.08809)
**On decomposing multigraphs into locally irregular submultigraphs**
by *Igor Grzelec, Mariusz Woźniak*
-/

@[expose] public section

namespace Arxiv.«2208.08809»

variable {V : Type*} [Fintype V]

open Classical in
/--
The multigraph ${}^2G$ doubles every edge of `G`. A colouring `c` of its edges assigns to each edge
$e$ of `G` and each of its two parallel copies `j : Fin 2` a colour $c(e, j)$. This is the degree of
`v` in the submultigraph formed by the copies of colour `i`.
-/
noncomputable def colourDegree (G : SimpleGraph V) (c : Sym2 V → Fin 2 → Fin 2) (i : Fin 2)
    (v : V) : ℕ :=
  ∑ w ∈ Finset.univ.filter (G.Adj v), (Finset.univ.filter fun j : Fin 2 => c s(v, w) j = i).card

/--
`c` is a locally irregular colouring of ${}^2G$ with two colours: whenever some copy of the edge
`uv` has colour `i`, the degrees of `u` and `v` in the submultigraph of colour `i` differ.
-/
def IsLocallyIrregularColouring (G : SimpleGraph V) (c : Sym2 V → Fin 2 → Fin 2) : Prop :=
  ∀ (i : Fin 2) (u v : V), G.Adj u v → (∃ j, c s(u, v) j = i) →
    colourDegree G c i u ≠ colourDegree G c i v

/--
**Local Irregularity Conjecture for 2-multigraphs** (Grzelec and Woźniak). For every connected
graph $G$ that is not $K_2$, the multigraph obtained by doubling each edge of $G$ admits a locally
irregular colouring with two colours, that is, $\mathrm{lir}({}^2G) \le 2$.

A connected graph is $K_2$ exactly when it has $2$ vertices, so the exception is stated that way.
-/
@[category research open, AMS 5]
theorem local_irregularity_two_multigraphs (G : SimpleGraph V) (hG : G.Connected)
    (hK2 : Fintype.card V ≠ 2) :
    ∃ c : Sym2 V → Fin 2 → Fin 2, IsLocallyIrregularColouring G c := by
  sorry

end Arxiv.«2208.08809»
