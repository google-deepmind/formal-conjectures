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
# Recolorability of `(2K₂, K₄)`-free graphs

For a graph `G` and an integer `ℓ > χ(G)`, the reconfiguration graph of the `ℓ`-colorings of `G`
has the proper `ℓ`-colorings of `G` as vertices, and two colorings are adjacent when they differ on
exactly one vertex. The graph `G` is *recolorable* if this reconfiguration graph is connected for
every `ℓ > χ(G)`.

Belavadi and Cameron determined which `(F₁, F₂)`-free graphs are recolorable when `F₁` and `F₂`
have at most four vertices, with the single exception of `(2K₂, K₄)`-free graphs. Gaspers and
Huang showed that these graphs are `4`-colorable, and the `3`-colorable case has been resolved.
The open question is whether every `(2K₂, K₄)`-free graph of chromatic number `4` is recolorable.
The paper proves it for three subclasses, including the `(2K₂, K₄, C₅)`-free graphs.

*Reference:* [arxiv/2607.07860](https://arxiv.org/abs/2607.07860)
**On the recolorability of `(2K₂, K₄)`-free graphs**
by *Henry Echeverría and Owen Henderschedt*
-/

@[expose] public section

namespace Arxiv.«2607.07860»

variable {V : Type*}

/-- The reconfiguration graph of the proper `ℓ`-colorings of `G`: two colorings are adjacent when
they differ on exactly one vertex. -/
def reconfigurationGraph (G : SimpleGraph V) (ℓ : ℕ) :
    SimpleGraph {c : V → Fin ℓ // ∀ u v, G.Adj u v → c u ≠ c v} :=
  SimpleGraph.fromRel fun c d => {v | c.1 v ≠ d.1 v}.ncard = 1

/-- A graph is *recolorable* if the reconfiguration graph of its `ℓ`-colorings is connected for
every `ℓ` larger than its chromatic number. -/
def IsRecolorable (G : SimpleGraph V) : Prop :=
  ∀ ℓ : ℕ, G.chromaticNumber < ℓ → (reconfigurationGraph G ℓ).Connected

/-- A graph is `2K₂`-free if it has no induced subgraph made of two disjoint edges with no edge
between them. -/
def Is2K2Free (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj c d → ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj b c →
    ¬ G.Adj b d → False

/--
**Recolorability of `(2K₂, K₄)`-free graphs.** Every finite `(2K₂, K₄)`-free graph of chromatic
number `4` is recolorable.
-/
@[category research open, AMS 5]
theorem recolorable_of_twoK2_free_K4_free [Finite V] (G : SimpleGraph V)
    (h2 : Is2K2Free G) (h4 : G.CliqueFree 4) (hχ : G.chromaticNumber = 4) :
    IsRecolorable G := by
  sorry

end Arxiv.«2607.07860»
