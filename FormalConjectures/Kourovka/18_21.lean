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
# Conjecture 18.21

by G. M. Bergman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.21.
-/

@[expose] public section

namespace Kourovka.«18.21»

/--
(B. H. Neumann and H. Neumann). Fix an integer $d\geqslant 2$. If $\mathfrak{V}$ is a variety of
groups such that all $d$-generated groups in $\mathfrak{V}$ are finite, must $\mathfrak{V}$ be
locally finite?

The variety $\mathfrak V$ is given by a set $W$ of laws. A variety is locally finite if all its
finitely generated groups are finite.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_21 :
    ∀ (d : ℕ) (W : Set (FreeGroup ℕ)), 2 ≤ d →
      (∀ (G : Type) (_ : Group G), Group.SatisfiesLaws W G →
        (∃ f : Fin d → G, Subgroup.closure (Set.range f) = ⊤) → Finite G) →
      ∀ (G : Type) (_ : Group G), Group.SatisfiesLaws W G → Group.FG G → Finite G := by
  sorry

end Kourovka.«18.21»
