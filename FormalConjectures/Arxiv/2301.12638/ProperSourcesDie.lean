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
# Does a model neuron that no other neuron excites always fall silent?

*Reference:* [arxiv/2301.12638](https://arxiv.org/abs/2301.12638)
**Graph rules for recurrent neural network dynamics: extended version**
by *C. Curto, K. Morrison*

Section 7.1, Open Question 13: in numerical experiments proper sources always
seem to die; the reference asks for a proof and reports that the general
conjecture remains open.

No nondegeneracy condition is asked of the network, so the statement is the
strongest form of the question. A trajectory is any function differentiable on
`[0, ∞)` that satisfies the equation there (right derivative at `0`); the
right-hand side is globally Lipschitz, so there is exactly one for each start.
The start is any point with nonnegative coordinates.
-/

@[expose] public section

namespace Arxiv.«2301.12638»

open Filter Topology

/-- The weights of the network of a directed graph on `n` neurons. `G i j` reads
"there is an edge from `i` to `j`". `W i j = -1 + ε` when the graph has the edge `j → i`,
`-1 - δ` when it has not, and `0` when `i = j`. -/
noncomputable def weight {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G] (ε δ : ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else if G j i then -1 + ε else -1 - δ

/-- The right-hand side of the network: `dx_i/dt = -x_i + max 0 (∑ j, W i j * x_j + θ)`. -/
noncomputable def field {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G] (ε δ θ : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -x i + max 0 ((∑ j, weight G ε δ i j * x j) + θ)

/-- A proper source: a neuron with no incoming edge and at least one outgoing edge. -/
def ProperSource {n : ℕ} (G : Fin n → Fin n → Prop) (s : Fin n) : Prop :=
  (∀ i, ¬ G i s) ∧ ∃ i, i ≠ s ∧ G s i

/-- For every graph, all legal parameters (`θ > 0`, `δ > 0`, `0 < ε < δ / (δ + 1)`) and every
start with nonnegative coordinates, the activity of a proper source tends to `0`. -/
@[category research open, question, AMS 34 92]
theorem proper_sources_die {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G] (ε δ θ : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε < δ / (δ + 1)) (hθ : 0 < θ)
    (s : Fin n) (hs : ProperSource G s)
    (x : ℝ → Fin n → ℝ) (h0 : ∀ i, 0 ≤ x 0 i)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (field G ε δ θ (x t)) (Set.Ici 0) t) :
    Tendsto (fun t => x t s) atTop (𝓝 0) := by
  sorry

end Arxiv.«2301.12638»
