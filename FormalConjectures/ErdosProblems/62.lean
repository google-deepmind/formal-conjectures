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
# Erdős Problem 62

*References:*
- [erdosproblems.com/62](https://www.erdosproblems.com/62)
- [Er87] Erdős, Paul, *Some problems on finite and infinite graphs*. Logic and combinatorics
  (Arcata, Calif., 1985), Contemp. Math. 65 (1987), 223-228.
- [Er90] Erdős, Paul, *Some of my favourite unsolved problems*. A tribute to Paul Erdős (1990),
  467-478.
- [Er95d] Erdős, Paul, *Some of my favourite problems in various branches of combinatorics*.
  Matematiche (Catania) 47 (1992), no. 2, 231-240 (1995).
- [Va99] Various, *Some of Paul's favorite problems*. Booklet produced for the conference "Paul
  Erdős and his mathematics", Budapest, July 1999 (1999), Problem 7.89.
-/

@[expose] public section

open Cardinal SimpleGraph

namespace Erdos62

/--
If $G_1, G_2$ are two graphs with chromatic number $\aleph_1$, must there exist a graph $G$
with chromatic number $4$ which is a subgraph of both $G_1$ and $G_2$?

"Subgraph" means a copy up to isomorphism, expressed by `SimpleGraph.IsContained` (`⊑`).
-/
@[category research open, AMS 3 5, question]
theorem erdos_62 :
    ∀ (V₁ V₂ : Type) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
        G₁.chromaticCardinal = ℵ_ 1 → G₂.chromaticCardinal = ℵ_ 1 →
          ∃ (W : Type) (G : SimpleGraph W), G.chromaticCardinal = 4 ∧ G ⊑ G₁ ∧ G ⊑ G₂ := by
  sorry

/--
The stronger version: if $G_1, G_2$ are two graphs with chromatic number $\aleph_1$, must
there exist a graph $G$ with chromatic number $\aleph_0$ which is a subgraph of both
$G_1$ and $G_2$?
-/
@[category research open, AMS 3 5, question]
theorem erdos_62.variants.aleph0 :
    ∀ (V₁ V₂ : Type) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
        G₁.chromaticCardinal = ℵ_ 1 → G₂.chromaticCardinal = ℵ_ 1 →
          ∃ (W : Type) (G : SimpleGraph W), G.chromaticCardinal = ℵ₀ ∧ G ⊑ G₁ ∧ G ⊑ G₂ := by
  sorry

/--
Erdős also asked [Er87]: given finitely many graphs $G_1, \dots, G_n$ with chromatic number
$\aleph_1$, must there be a graph $H$ with chromatic number $4$ which is a subgraph of every
$G_i$?
-/
@[category research open, AMS 3 5, question]
theorem erdos_62.variants.finite_collection :
    ∀ (n : ℕ) (V : Fin n → Type) (G : ∀ i, SimpleGraph (V i)),
        (∀ i, (G i).chromaticCardinal = ℵ_ 1) →
          ∃ (W : Type) (H : SimpleGraph W), H.chromaticCardinal = 4 ∧ ∀ i, H ⊑ G i := by
  sorry

/--
The stronger version of `erdos_62.variants.finite_collection` [Er87]: given finitely many graphs
$G_1, \dots, G_n$ with chromatic number $\aleph_1$, must there be a graph $H$ with chromatic
number $\aleph_0$ which is a subgraph of every $G_i$?
-/
@[category research open, AMS 3 5, question]
theorem erdos_62.variants.finite_collection_aleph0 :
    ∀ (n : ℕ) (V : Fin n → Type) (G : ∀ i, SimpleGraph (V i)),
        (∀ i, (G i).chromaticCardinal = ℵ_ 1) →
          ∃ (W : Type) (H : SimpleGraph W), H.chromaticCardinal = ℵ₀ ∧ ∀ i, H ⊑ G i := by
  sorry

/--
Erdős wrote [Er87] that 'probably' every graph with chromatic number $\aleph_1$ contains as
subgraphs all graphs with chromatic number $4$ with sufficiently large girth.

We state this for finite graphs $H$. The girth bound $g$ may depend on $G$. Since there are
finite graphs with chromatic number $4$ and arbitrarily large girth, a positive answer implies
a positive answer to `erdos_62`.

The answer is no: Brown gave a Lean proof, registered as
[PALOMAR-2026-12-21-000072](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000072).
-/
@[category research solved, AMS 3 5, question,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000072"]
theorem erdos_62.variants.large_girth :
    ¬ ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
        ∃ g : ℕ, ∀ (W : Type) [Finite W] (H : SimpleGraph W),
          H.chromaticCardinal = 4 → g ≤ H.girth → H ⊑ G := by
  sorry

/-! ## Relations between the variants -/

/-- A positive answer to `erdos_62.variants.aleph0` gives a positive answer to `erdos_62`. -/
@[category API, AMS 5]
theorem erdos_62_of_aleph0
    (h : ∀ (V₁ V₂ : Type) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      G₁.chromaticCardinal = ℵ_ 1 → G₂.chromaticCardinal = ℵ_ 1 →
        ∃ (W : Type) (G : SimpleGraph W), G.chromaticCardinal = ℵ₀ ∧ G ⊑ G₁ ∧ G ⊑ G₂) :
    ∀ (V₁ V₂ : Type) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      G₁.chromaticCardinal = ℵ_ 1 → G₂.chromaticCardinal = ℵ_ 1 →
        ∃ (W : Type) (G : SimpleGraph W), G.chromaticCardinal = 4 ∧ G ⊑ G₁ ∧ G ⊑ G₂ := by
  intro V₁ V₂ G₁ G₂ h₁ h₂
  obtain ⟨W, H, hH, hs₁, hs₂⟩ := h V₁ V₂ G₁ G₂ h₁ h₂
  obtain ⟨W', H', hH', hs⟩ := exists_isContained_chromaticCardinal_eq_four H
    (not_colorable_three_of_chromaticCardinal_eq_aleph0 hH)
  exact ⟨W', H', hH', hs.trans hs₁, hs.trans hs₂⟩

/-- The graphs `G₁, G₂` as a `Fin 2`-indexed family. -/
def pairFamily {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ∀ i : Fin 2, SimpleGraph (![V₁, V₂] i) :=
  fun i => Fin.cases (motive := fun i => SimpleGraph (![V₁, V₂] i)) G₁
    (fun j => Fin.cases (motive := fun j => SimpleGraph (![V₁, V₂] j.succ)) G₂
      (fun k => k.elim0) j) i

/-- A positive answer to `erdos_62.variants.finite_collection` gives a positive answer to
`erdos_62`. -/
@[category API, AMS 5]
theorem erdos_62_of_finite_collection
    (h : ∀ (n : ℕ) (V : Fin n → Type) (G : ∀ i, SimpleGraph (V i)),
      (∀ i, (G i).chromaticCardinal = ℵ_ 1) →
        ∃ (W : Type) (H : SimpleGraph W), H.chromaticCardinal = 4 ∧ ∀ i, H ⊑ G i) :
    ∀ (V₁ V₂ : Type) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      G₁.chromaticCardinal = ℵ_ 1 → G₂.chromaticCardinal = ℵ_ 1 →
        ∃ (W : Type) (G : SimpleGraph W), G.chromaticCardinal = 4 ∧ G ⊑ G₁ ∧ G ⊑ G₂ := by
  intro V₁ V₂ G₁ G₂ h₁ h₂
  obtain ⟨W, H, hH, hs⟩ := h 2 ![V₁, V₂] (pairFamily G₁ G₂) fun i => by
    fin_cases i
    exacts [h₁, h₂]
  exact ⟨W, H, hH, hs 0, hs 1⟩

end Erdos62
