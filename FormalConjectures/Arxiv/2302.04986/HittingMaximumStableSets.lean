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
# Hitting all maximum stable sets in `P₅`-free graphs

*Reference:* [arXiv:2302.04986](https://arxiv.org/abs/2302.04986)

**Hitting all maximum stable sets in `P₅`-free graphs**
by *Sepehr Hajebi, Yanjia Li, Sophie Spirkl*

For a finite graph `G`, let `η(G)` be the smallest size of a set of vertices meeting every maximum
stable set of `G`. A class of graphs is `η`-bounded if `η(G) ≤ f(ω(G))` for some function `f` and
every graph `G` in the class. The authors conjecture an analogue of the Gyárfás–Sumner
conjecture: for every forest `H`, the class of `H`-free graphs is `η`-bounded.
-/

@[expose] public section

open SimpleGraph

namespace Arxiv.«2302.04986»

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A set `X` of vertices is a hitting set of `G` if it meets every maximum stable set of `G`. -/
def IsHittingSet (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card = G.indepNum → (X ∩ S).Nonempty

/-- `η(G)`, the smallest cardinality of a hitting set of `G`. -/
noncomputable def eta (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ X : Finset V, X.card = k ∧ IsHittingSet G X}

/-- The class of graphs with no induced copy of `H` is `η`-bounded by `f` if every finite graph
`G` with no induced copy of `H` satisfies `η(G) ≤ f(ω(G))`. -/
def IsEtaBoundedBy {W : Type} (H : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ¬ SimpleGraph.IsIndContained H G → eta G ≤ f G.cliqueNum

/-- **Conjecture 1.8** (Hajebi, Li, Spirkl), the Gyárfás–Sumner conjecture for `η`-boundedness:
for every forest `H` there is a function `f : ℕ → ℕ` such that every `H`-free graph `G` satisfies
`η(G) ≤ f(ω(G))`. -/
@[category research open, AMS 5]
theorem eta_bounded_of_isAcyclic :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      H.IsAcyclic → ∃ f : ℕ → ℕ, IsEtaBoundedBy H f := by
  sorry

end Arxiv.«2302.04986»
