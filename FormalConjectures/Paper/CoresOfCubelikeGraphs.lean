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
# Cores of cubelike graphs

*References:*
* [Open Problem Garden, Cores of Cayley graphs]
  (http://www.openproblemgarden.org/op/cores_of_cayley_graphs)
* [NS08] J. Nešetřil and R. Šámal, *On tension-continuous mappings*, European J. Combin. 29
  (2008), 1025--1054.
* [MPRR18] L. Mančinska, I. Pivotto, D. E. Roberson and G. Royle, *Cores of cubelike graphs*,
  [arXiv:1808.02051](https://arxiv.org/abs/1808.02051).
-/

@[expose] public section

open SimpleGraph

namespace CoresOfCubelikeGraphs

variable {V W : Type*}

/-- A finite simple graph is **cubelike** if it is isomorphic to a Cayley graph of an elementary
abelian $2$-group $\mathbb{Z}_2^n$. -/
def IsCubelike (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (S : Set (Fin n → ZMod 2)), Nonempty (G ≃g SimpleGraph.addCayley S)

/-- A graph is a **core** if every homomorphism from the graph to itself is bijective. -/
def IsCore (G : SimpleGraph V) : Prop :=
  ∀ f : G →g G, Function.Bijective f

/--
**Cores of cubelike graphs** (Nešetřil--Šámal, 2008).

Is the core of every cubelike graph itself cubelike?

A graph is *cubelike* if it is a Cayley graph of an elementary abelian $2$-group
$\mathbb{Z}_2^n$. The core of a graph is its smallest subgraph to which it admits a
homomorphism; it is unique up to isomorphism, and it is realised by an induced subgraph that is
a core and receives a homomorphism from the whole graph. Mančinska, Pivotto, Roberson and Royle
[MPRR18] showed that the core of a cubelike graph inherits many structural, spectral and
group-theoretic properties of its host, and that a cubelike graph with a non-cubelike core has at
least $128$ vertices.
-/
@[category research open, question, AMS 5]
theorem cores_of_cubelike_graphs :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), IsCubelike G →
      ∀ s : Set V, IsCore (G.induce s) → Nonempty (G →g G.induce s) → IsCubelike (G.induce s) := by
  sorry

/-- The empty connection set gives the empty graph, which is cubelike. -/
@[category test, AMS 5]
theorem isCubelike_bot_zmod : IsCubelike (SimpleGraph.addCayley (∅ : Set (Fin 1 → ZMod 2))) :=
  ⟨1, ∅, ⟨RelIso.refl _⟩⟩

/-- A Cayley graph of $\mathbb{Z}_2^n$ is cubelike. -/
@[category test, AMS 5]
theorem isCubelike_addCayley (n : ℕ) (S : Set (Fin n → ZMod 2)) :
    IsCubelike (SimpleGraph.addCayley S) :=
  ⟨n, S, ⟨RelIso.refl _⟩⟩

/-- A graph with at most one vertex is a core, since every map on it is bijective. -/
@[category test, AMS 5]
theorem isCore_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : IsCore G :=
  fun _f => ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨b, Subsingleton.elim _ _⟩⟩

/-- Every graph admits a homomorphism to itself, namely the identity. -/
@[category test, AMS 5]
theorem nonempty_hom_self (G : SimpleGraph V) : Nonempty (G →g G) :=
  ⟨SimpleGraph.Hom.id⟩

end CoresOfCubelikeGraphs
