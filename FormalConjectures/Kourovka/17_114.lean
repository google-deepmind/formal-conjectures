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
# Problem 17.114

by J. Wiegold

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.114.
-/

@[expose] public section

namespace Kourovka.«17.114»

open Monoid

/--
Does every generalized free product (with amalgamation) of two non-trivial groups have
maximal subgroups?

The generalized free product of groups $G_0$ and $G_1$ with amalgamated subgroup $H$, given by
injective homomorphisms $\varphi_i : H \to G_i$, is the pushout `Monoid.PushoutI φ`. A maximal
subgroup is a coatom of the subgroup lattice (`IsCoatom`).
The image of $H$ is required to be a proper subgroup of both factors, so that the amalgamated
splitting is nontrivial.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_114 {H : Type} [Group H] {G : Fin 2 → Type} [∀ i, Group (G i)]
    (φ : ∀ i, H →* G i) (hφ : ∀ i, Function.Injective (φ i))
    (hproper : ∀ i, ¬ Function.Surjective (φ i))
    (hG : ∀ i, Nontrivial (G i)) :
    ∃ M : Subgroup (PushoutI φ), IsCoatom M := by
  sorry

end Kourovka.«17.114»
