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
# Vizing's planar graph conjecture

Vizing's theorem (1964) states that the chromatic index $\chi'(G)$ of any finite simple graph $G$
with maximum degree $\Delta(G)$ is either $\Delta(G)$ (Class 1) or $\Delta(G) + 1$ (Class 2).
In 1965, Vizing proved that every finite planar graph with maximum degree $\Delta(G) \ge 8$ is of
Class 1, constructed Class 2 planar graphs for every $\Delta \in \{2, 3, 4, 5\}$, and conjectured
that every finite planar graph with $\Delta(G) \ge 6$ is of Class 1.

Sanders and Zhao (2001) and independently Zhang (2000) proved the $\Delta = 7$ case, leaving
$\Delta = 6$ as the sole open case of Vizing's planar graph conjecture.

Planarity is formalized via Wagner's theorem (1937): a finite simple graph is planar if and only if
it contains neither $K_5$ nor $K_{3,3}$ as a graph minor.

*References:*
* [Vi65] V. G. Vizing, *Critical graphs with given chromatic class* (in Russian),
  Diskret. Analiz 5 (1965), 9–17.
* [SZ01] D. P. Sanders and Y. Zhao, *Planar graphs of maximum degree seven are class I*,
  J. Combin. Theory Ser. B 83 (2001), no. 2, 201–212.
  [doi:10.1006/jctb.2001.2047](https://doi.org/10.1006/jctb.2001.2047)
* [Zh00] L. Zhang, *Every planar graph with maximum degree 7 is of class 1*,
  Graphs Combin. 16 (2000), no. 4, 467–495.
  [doi:10.1007/s003730070009](https://doi.org/10.1007/s003730070009)
* [Wikipedia](https://en.wikipedia.org/wiki/Vizing%27s_theorem#Planar_graphs)
-/

@[expose] public section

open SimpleGraph

namespace VizingPlanarGraphConjecture

/--
A graph $H$ on vertex type $W$ is a **graph minor** of a graph $G$ on vertex type $V$ if there is
a family of pairwise disjoint, nonempty vertex subsets (branch sets) $B : W \to \operatorname{Set} V$,
each inducing a connected subgraph of $G$, such that every edge of $H$ corresponds to at least one
edge of $G$ between the corresponding branch sets.
-/
def HasMinor {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ B : W → Set V,
    (∀ w, (B w).Nonempty) ∧
    (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂)) ∧
    (∀ w, (G.induce (B w)).Connected) ∧
    (∀ w₁ w₂, H.Adj w₁ w₂ → ∃ u ∈ B w₁, ∃ v ∈ B w₂, G.Adj u v)

/--
By Wagner's theorem (1937), a finite simple graph $G$ is **planar** if and only if it contains
neither $K_5$ nor $K_{3,3}$ as a graph minor.
-/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ HasMinor G (⊤ : SimpleGraph (Fin 5)) ∧
  ¬ HasMinor G (completeBipartiteGraph (Fin 3) (Fin 3))

/--
**Vizing's planar graph conjecture (1965), the remaining open case $\Delta = 6$.**

Every finite simple planar graph with maximum degree $6$ is of Class 1, i.e., admits a proper
$6$-edge-coloring.
-/
@[category research open, AMS 5]
theorem vizing_planar_graph_conjecture
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hplanar : IsPlanar G) (hdeg : G.maxDegree = 6) :
    G.EdgeColorable 6 := by
  sorry

/--
**Vizing's planar graph conjecture (1965), general form ($\Delta \ge 6$).**

Every finite simple planar graph with maximum degree $\Delta(G) \ge 6$ is of Class 1, i.e.,
admits a proper $\Delta(G)$-edge-coloring. (The cases $\Delta \ge 8$ were proved by Vizing [Vi65]
and $\Delta = 7$ by Zhang [Zh00] and Sanders–Zhao [SZ01], so this is equivalent to the $\Delta = 6$
case.)
-/
@[category research open, AMS 5]
theorem vizing_planar_graph_conjecture.variants.ge_six
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hplanar : IsPlanar G) (hdeg : 6 ≤ G.maxDegree) :
    G.EdgeColorable G.maxDegree := by
  sorry

/-! ### Sanity checks -/

/-- Every graph is a minor of itself (using singleton branch sets). -/
@[category API, AMS 5]
theorem hasMinor_refl {V : Type*} (G : SimpleGraph V) : HasMinor G G := by
  refine ⟨fun v => {v}, fun v => ⟨v, rfl⟩, fun v w hvw => Set.disjoint_singleton.mpr hvw, ?_, ?_⟩
  · intro v
    have : Nonempty ↑({v} : Set V) := ⟨⟨v, rfl⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : a = ⟨v, rfl⟩ := Subtype.ext a.2
    have hb : b = ⟨v, rfl⟩ := Subtype.ext b.2
    rw [ha, hb]
  · intro v w hvw
    exact ⟨v, rfl, w, rfl, hvw⟩

/-- If $H$ is a minor of $G$ on finite vertex sets, then $|V(H)| \le |V(G)|$. -/
@[category API, AMS 5]
theorem card_le_of_hasMinor {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : HasMinor G H) :
    Fintype.card W ≤ Fintype.card V := by
  rcases h with ⟨B, hne, hdisj, -, -⟩
  choose f hf using hne
  refine Fintype.card_le_of_injective f fun w₁ w₂ hEq => ?_
  by_contra hne_w
  exact Set.disjoint_left.mp (hdisj w₁ w₂ hne_w) (hf w₁) (hEq ▸ hf w₂)

/-- Every finite graph on at most 4 vertices is planar. -/
@[category test, AMS 5]
theorem isPlanar_of_card_le_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 4) : IsPlanar G := by
  constructor
  · intro h
    have := card_le_of_hasMinor h
    simp only [Fintype.card_fin] at this
    omega
  · intro h
    have := card_le_of_hasMinor h
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega

/-- The empty graph on any vertex set is planar. -/
@[category test, AMS 5]
theorem isPlanar_bot {V : Type*} : IsPlanar (⊥ : SimpleGraph V) := by
  constructor
  · rintro ⟨B, -, -, -, hadj⟩
    have h01 : (⊤ : SimpleGraph (Fin 5)).Adj 0 1 := by decide
    obtain ⟨u, -, v, -, huv⟩ := hadj 0 1 h01
    exact huv
  · rintro ⟨B, -, -, -, hadj⟩
    have h01 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0) :=
      Or.inl ⟨rfl, rfl⟩
    obtain ⟨u, -, v, -, huv⟩ := hadj _ _ h01
    exact huv

/-- $K_5$ is not planar. -/
@[category test, AMS 5]
theorem not_isPlanar_K5 : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) :=
  fun h => h.1 (hasMinor_refl _)

/-- $K_{3,3}$ is not planar. -/
@[category test, AMS 5]
theorem not_isPlanar_K33 : ¬ IsPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  fun h => h.2 (hasMinor_refl _)

/--
The triangle $K_3$ is a planar graph with maximum degree $2$ that is not $2$-edge-colorable
(a Class 2 planar graph), illustrating that the degree bound in Vizing's conjecture is necessary.
-/
@[category test, AMS 5]
theorem triangle_planar_class_two :
    IsPlanar (⊤ : SimpleGraph (Fin 3)) ∧
    (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 ∧
    ¬ (⊤ : SimpleGraph (Fin 3)).EdgeColorable 2 := by
  refine ⟨isPlanar_of_card_le_four _ (by simp), by decide, ?_⟩
  rintro ⟨c, hc⟩
  let e01 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
  let e12 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩
  let e02 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 2), by decide⟩
  have h1 : c e01 ≠ c e12 := hc e01 e12 (by decide) ⟨1, by simp [e01], by simp [e12]⟩
  have h2 : c e01 ≠ c e02 := hc e01 e02 (by decide) ⟨0, by simp [e01], by simp [e02]⟩
  have h3 : c e12 ≠ c e02 := hc e12 e02 (by decide) ⟨2, by simp [e12], by simp [e02]⟩
  omega

/-- $K_4$ is a planar graph with maximum degree $3$ that is $3$-edge-colorable (Class 1). -/
@[category test, AMS 5]
theorem K4_planar_class_one :
    IsPlanar (⊤ : SimpleGraph (Fin 4)) ∧
    (⊤ : SimpleGraph (Fin 4)).maxDegree = 3 ∧
    (⊤ : SimpleGraph (Fin 4)).EdgeColorable 3 := by
  refine ⟨isPlanar_of_card_le_four _ (by simp), by decide, ?_⟩
  let color : Sym2 (Fin 4) → Fin 3 := fun e =>
    if e = s(0, 1) ∨ e = s(2, 3) then 0
    else if e = s(0, 2) ∨ e = s(1, 3) then 1
    else 2
  refine ⟨fun e => color e.1, ?_⟩
  intro e f hef ⟨v, hve, hvf⟩
  fin_cases v <;> revert e f hef hve hvf <;> decide

end VizingPlanarGraphConjecture
