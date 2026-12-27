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
# Mathoverflow 153208: Automorphisms of the poset of graphs ordered by subgraph inclusion

For $n \geq 5$, let $\mathcal{P}_n$ be the set of isomorphism classes of simple graphs on $n$
vertices, ordered by $G \le H$ if and only if $G$ is isomorphic to a (not necessarily induced)
subgraph of $H$. This file asks whether $\mathcal{P}_n$ has no nontrivial automorphism.

The question notes that this would follow from the set form of the edge reconstruction
conjecture, since an automorphism is determined by where it sends the classes covered by the
top element, which are the edge-deleted subgraphs of the complete graph.

*References:*
- [mathoverflow/153208](https://mathoverflow.net/questions/153208).
-/

@[expose] public section

namespace Mathoverflow153208

/-- The equivalence relation of graph isomorphism on simple graphs with vertex set `Fin n`. -/
def isoSetoid (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- $\mathcal{P}_n$, the isomorphism classes of simple graphs on $n$ vertices. -/
def GraphClass (n : ℕ) : Type := Quotient (isoSetoid n)

/-- The subgraph ordering: the class of $G$ is at most the class of $H$ if some injective map
from the vertices of $G$ to the vertices of $H$ preserves adjacency. -/
instance (n : ℕ) : LE (GraphClass n) where
  le := Quotient.lift₂
    (fun G H : SimpleGraph (Fin n) =>
      ∃ f : Fin n ↪ Fin n, ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    (by
      rintro G H G' H' ⟨e⟩ ⟨e'⟩
      apply propext
      constructor
      · rintro ⟨f, hf⟩
        refine ⟨e.symm.toEquiv.toEmbedding.trans (f.trans e'.toEquiv.toEmbedding), ?_⟩
        intro a b hab
        have h1 : G.Adj (e.symm a) (e.symm b) := by
          simpa using (e.symm.map_rel_iff (a := a) (b := b)).2 hab
        have h2 := hf _ _ h1
        simpa using (e'.map_rel_iff (a := f (e.symm a)) (b := f (e.symm b))).2 h2
      · rintro ⟨f, hf⟩
        refine ⟨e.toEquiv.toEmbedding.trans (f.trans e'.symm.toEquiv.toEmbedding), ?_⟩
        intro a b hab
        have h1 : G'.Adj (e a) (e b) := (e.map_rel_iff (a := a) (b := b)).2 hab
        have h2 := hf _ _ h1
        simpa using (e'.symm.map_rel_iff (a := f (e a)) (b := f (e b))).2 h2)

/-- For every $n \geq 5$, is the identity the only order automorphism of $\mathcal{P}_n$? -/
@[category research open, question, AMS 5 6]
theorem mathoverflow_153208 :
    ∀ n : ℕ, 5 ≤ n →
      ∀ φ : GraphClass n ≃o GraphClass n, ∀ G : GraphClass n, φ G = G := by
  sorry

end Mathoverflow153208
