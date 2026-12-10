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
# Clique factors in powers of graphs

*Reference:* [arXiv:2210.17489](https://arxiv.org/abs/2210.17489)

**Clique factors in powers of graphs**
by *Ajit A. Diwan, Aniruddha R. Joshi*

The `k`th power `G^k` of a graph `G` joins two vertices when `G` has a path between them of
length at most `k`. A `K_r`-factor is a spanning subgraph whose components are all copies of `K_r`.
For connected `G` of order divisible by `r`, `G^(2r-2)` has a `K_r`-factor, and this is best
possible. The authors conjecture that for 2-connected graphs the power `r` already suffices. The
cases `r ≤ 4` are known.
-/

@[expose] public section

open SimpleGraph

namespace Arxiv.«2210.17489»

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A graph is 2-connected if it has at least three vertices, is connected, and stays connected
after deleting any one vertex. -/
def IsTwoConnected (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce {w | w ≠ v}).Connected

/-- Two vertices are within distance `k` in `G` if some walk of length at most `k` joins them. -/
def WithinDist (G : SimpleGraph V) (k : ℕ) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.length ≤ k

/-- `G^k` has a `K_r`-factor: the vertex set splits into parts of size `r`, any two vertices of a
part being joined by a walk of length at most `k` in `G`. -/
def HasPowerCliqueFactor (G : SimpleGraph V) (k r : ℕ) : Prop :=
  ∃ P : Finpartition (Finset.univ : Finset V),
    ∀ part ∈ P.parts, part.card = r ∧ ∀ u ∈ part, ∀ v ∈ part, u ≠ v → WithinDist G k u v

/-- **Conjecture 1** (Diwan, Joshi). If `G` is a 2-connected graph whose order is divisible by `r`,
then `G^r` contains a `K_r`-factor. -/
@[category research open, AMS 5]
theorem clique_factor_power_of_isTwoConnected (r : ℕ) (hr : 0 < r) (G : SimpleGraph V)
    (hG : IsTwoConnected G) (hdiv : r ∣ Fintype.card V) :
    HasPowerCliqueFactor G r r := by
  sorry

end Arxiv.«2210.17489»
