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
# Zeeman's conjecture

In 1964, E. C. Zeeman conjectured that if $K$ is a contractible finite $2$-dimensional polyhedron,
then the product $K \times [0, 1]$ is collapsible, meaning that it admits a triangulation as a
simplicially collapsible finite abstract simplicial complex.

By the $3$-dimensional Hauptvermutung (E. M. Brown, 1969), two finite $3$-dimensional simplicial
complexes have homeomorphic geometric realizations if and only if they are PL-homeomorphic, so
expressing triangulation via topological homeomorphism $|L| \cong |K| \times [0, 1]$ is equivalent
to the PL-topological formulation. Zeeman's conjecture is known to imply both the $3$-dimensional
Poincaré conjecture and the Andrews–Curtis conjecture.

*References:*

* [Wikipedia, Zeeman conjecture](https://en.wikipedia.org/wiki/Zeeman_conjecture)
* E. C. Zeeman, *On the dunce hat*, Topology **2** (1964), 341–358.
* A. Kupers, *Zeeman's Conjecture*, Graduate Journal of Mathematics **6** (2021).
-/

@[expose] public section

namespace ZeemanConjecture

/-- A simplicial complex has dimension at most `d` if every face has at most `d + 1` vertices. -/
def HasDimLe {V : Type*} (K : PreAbstractSimplicialComplex V) (d : ℕ) : Prop :=
  ∀ s ∈ K.faces, s.card ≤ d + 1

/-- The geometric realization `|K|` of a finite abstract simplicial complex `K` on vertex type `V`,
defined as the subspace of `V → ℝ` consisting of convex combinations supported on some face of
`K`. -/
def GeometricRealization {V : Type*} [Fintype V] (K : PreAbstractSimplicialComplex V) :
    Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ s ∈ K.faces, ∀ v, x v ≠ 0 → v ∈ s}

/-- An elementary simplicial collapse `K ↘ᵉ K'` removes a free face `σ` together with the unique
face `τ` of `K` strictly containing `σ`, where `τ` has one more vertex than `σ`. -/
def ElemCollapse {V : Type*} (K K' : PreAbstractSimplicialComplex V) : Prop :=
  ∃ σ τ : Finset V,
    σ ∈ K.faces ∧
    τ ∈ K.faces ∧
    σ ⊂ τ ∧
    τ.card = σ.card + 1 ∧
    (∀ ρ ∈ K.faces, σ ⊂ ρ → ρ = τ) ∧
    K'.faces = K.faces \ {σ, τ}

/-- A simplicial complex collapses to another if it can be reduced to it by a finite sequence of
elementary collapses. -/
def CollapsesTo {V : Type*} (K K' : PreAbstractSimplicialComplex V) : Prop :=
  Relation.ReflTransGen ElemCollapse K K'

/-- A simplicial complex is collapsible if it collapses to a single vertex. -/
def Collapsible {V : Type*} (K : PreAbstractSimplicialComplex V) : Prop :=
  ∃ (K' : PreAbstractSimplicialComplex V) (v : V),
    CollapsesTo K K' ∧ K'.faces = {{v}}

/--
**Zeeman's conjecture.**

If $K$ is a finite $2$-dimensional abstract simplicial complex whose geometric realization $|K|$
is contractible, then there exists a collapsible finite abstract simplicial complex $L$ whose
geometric realization $|L|$ is homeomorphic to $|K| \times [0, 1]$.
-/
@[category research open, AMS 55 57]
theorem zeeman_conjecture (V : Type) [Fintype V] (K : PreAbstractSimplicialComplex V)
    (hdim : HasDimLe K 2) (hK : ContractibleSpace (GeometricRealization K)) :
    ∃ (W : Type) (_ : Fintype W) (L : PreAbstractSimplicialComplex W),
      Collapsible L ∧
      Nonempty (GeometricRealization L ≃ₜ GeometricRealization K × Set.Icc (0 : ℝ) 1) := by
  sorry

/-- A single-vertex simplicial complex is collapsible. -/
@[category test, AMS 55 57]
theorem collapsible_of_single_vertex {V : Type*} (K : PreAbstractSimplicialComplex V)
    (v : V) (hK : K.faces = {{v}}) :
    Collapsible K :=
  ⟨K, v, Relation.ReflTransGen.refl, hK⟩

/-- The empty simplicial complex is not collapsible. -/
@[category test, AMS 55 57]
theorem not_collapsible_bot (V : Type*) :
    ¬ Collapsible (⊥ : PreAbstractSimplicialComplex V) := by
  rintro ⟨K', v, hcol, hK'⟩
  have hbot : K' = ⊥ := by
    clear hK'
    induction hcol with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih
      obtain ⟨σ, _, hσ, _⟩ := hbc
      exact hσ.elim
  rw [hbot] at hK'
  have : ({v} : Finset V) ∈ (⊥ : PreAbstractSimplicialComplex V).faces := by
    rw [hK']
    exact Set.mem_singleton ({v} : Finset V)
  exact this

/-- The `1`-simplex (single edge) on `Fin 2`. -/
def edgeComplex : PreAbstractSimplicialComplex (Fin 2) where
  faces := {{0}, {1}, {0, 1}}
  isRelLowerSet_faces := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · refine ⟨Finset.singleton_nonempty 0, fun t hts ht ↦ ?_⟩
      rcases Finset.subset_singleton_iff.mp hts with rfl | rfl
      · exact (ht.ne_empty rfl).elim
      · exact Or.inl rfl
    · refine ⟨Finset.singleton_nonempty 1, fun t hts ht ↦ ?_⟩
      rcases Finset.subset_singleton_iff.mp hts with rfl | rfl
      · exact (ht.ne_empty rfl).elim
      · exact Or.inr (Or.inl rfl)
    · refine ⟨⟨0, by simp⟩, fun t hts ht ↦ ?_⟩
      by_cases h0 : (0 : Fin 2) ∈ t <;> by_cases h1 : (1 : Fin 2) ∈ t
      · right; right
        ext x
        fin_cases x <;> simp [h0, h1]
      · left
        ext x
        fin_cases x <;> simp [h0, h1]
      · right; left
        ext x
        fin_cases x <;> simp [h0, h1]
      · exfalso
        obtain ⟨x, hx⟩ := ht
        fin_cases x
        · exact h0 hx
        · exact h1 hx

/-- The single-vertex complex `{0}` on `Fin 2`. -/
def vertexZeroComplex : PreAbstractSimplicialComplex (Fin 2) where
  faces := {{0}}
  isRelLowerSet_faces := by
    intro s hs
    rcases hs with rfl
    refine ⟨Finset.singleton_nonempty 0, fun t hts ht ↦ ?_⟩
    rcases Finset.subset_singleton_iff.mp hts with rfl | rfl
    · exact (ht.ne_empty rfl).elim
    · rfl

/-- The `1`-simplex has dimension at most `1`. -/
@[category test, AMS 55 57]
theorem hasDimLe_edgeComplex : HasDimLe edgeComplex 1 := by
  intro s hs
  rcases hs with rfl | rfl | rfl <;> decide

/-- The `1`-simplex collapses to a single vertex and is therefore collapsible. -/
@[category test, AMS 55 57]
theorem collapsible_edgeComplex : Collapsible edgeComplex := by
  refine ⟨vertexZeroComplex, 0, Relation.ReflTransGen.single ?_, rfl⟩
  refine ⟨{1}, {0, 1}, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by decide, by decide, ?_, ?_⟩
  · intro ρ hρ hsub
    rcases hρ with rfl | rfl | rfl
    · exfalso; exact absurd hsub (by decide)
    · exfalso; exact absurd hsub (by decide)
    · rfl
  · ext s
    simp only [vertexZeroComplex, edgeComplex, Set.mem_singleton_iff, Set.mem_sdiff,
      Set.mem_insert_iff]
    constructor
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rintro (h | h) <;> exact absurd h (by decide)
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · rfl
      · exact (hnot (Or.inl rfl)).elim
      · exact (hnot (Or.inr rfl)).elim

end ZeemanConjecture
