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
# Problem 10.8

by V. I. Arnautov, A. V. Mikhalev

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 10.8.
-/

@[expose] public section

namespace Kourovka.«10.8»

/-- A topological group $G$ embeds into the multiplicative semigroup of a topological ring $R$
if there is a multiplicative map $G \to R$ that is a topological embedding. -/
def EmbedsInMultiplicativeSemigroup (G R : Type*) [Group G] [TopologicalSpace G]
    [Mul R] [TopologicalSpace R] : Prop :=
  ∃ f : MulHom G R, Topology.IsEmbedding f

/--
Does there exist a topological group which cannot be embedded in the multiplicative semigroup
of any topological ring?

Rings are associative and need not have an identity. No separation axioms are imposed.

The answer is affirmative. Nilradical's pinned theorem $\texttt{K108.kourovka\_10\_8}$ gives a
Hausdorff witness and rules out embeddings into even nonunital, nonassociative topological rings,
with no separation assumption on the target, so it covers the associative targets quantified over
here. [Result and verification record](https://nilradical.ai/results/kourovka-10-8/).
-/
@[category research solved, question, AMS 20 22]
theorem kourovka_10_8 :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsTopologicalGroup G ∧
      ∀ (R : Type) (_ : NonUnitalRing R) (_ : TopologicalSpace R), IsTopologicalRing R →
        ¬ EmbedsInMultiplicativeSemigroup G R := by
  sorry

/-- If a topological group embeds into a topological ring, the underlying map is injective. -/
@[category test, AMS 20]
theorem injective_of_embedding {G R : Type*} [Group G] [TopologicalSpace G]
    [Mul R] [TopologicalSpace R] (h : EmbedsInMultiplicativeSemigroup G R) :
    ∃ f : MulHom G R, Function.Injective f := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.injective⟩

end Kourovka.«10.8»
