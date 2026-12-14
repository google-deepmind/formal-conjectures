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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Embeddings of graphs in orientable surfaces

Mathlib has no notion of a graph drawn on a surface. This file gives the standard combinatorial
description through rotation systems.

A *rotation system* of a graph chooses a cyclic order of the darts at each vertex. By the
Heffter–Edmonds–Ringel rotation principle, the rotation systems of a finite connected graph
correspond to its cellular embeddings in closed orientable surfaces, up to equivalence. The
faces of the embedding are the orbits of the face-tracing permutation `d ↦ σ (d.symm)`, and the
genus $g$ of the surface is given by Euler's formula $|V| - |E| + |F| = 2 - 2g$.

The genus of a graph is the sum of the genera of its connected components
(Battle–Harary–Kodama–Youngs), and a graph embeds in the orientable surface $S_n$ of genus $n$
if and only if its genus is at most $n$. We therefore define `EmbedsInOrientableSurface G n` by
asking for a rotation system whose summed Euler genus is at most $n$. An isolated vertex has no
darts, so it is counted as one extra face.

*References:*
- [MoTh01] Mohar, B. and Thomassen, C., *Graphs on Surfaces*. Johns Hopkins University Press
  (2001), Chapters 3 and 4.
- [BHKY62] Battle, J., Harary, F., Kodama, Y. and Youngs, J. W. T., *Additivity of the genus of
  a graph*. Bull. Amer. Math. Soc. 68 (1962), 565-568.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- `σ` is a *rotation system* of `G`: it sends each dart to a dart with the same tail, and it
permutes the darts at each vertex in a single cycle. -/
def IsRotationSystem (σ : Equiv.Perm G.Dart) : Prop :=
  (∀ d, (σ d).fst = d.fst) ∧ ∀ d d' : G.Dart, d.fst = d'.fst → σ.SameCycle d d'

/-- The face-tracing permutation `d ↦ σ (d.symm)` of a rotation system `σ`. Its orbits are the
faces of the corresponding embedding. -/
def faceTracing (σ : Equiv.Perm G.Dart) : Equiv.Perm G.Dart :=
  σ * Dart.symm_involutive.toPerm
/-- The number of faces of the embedding given by the rotation system `σ`: the orbits of the
face-tracing permutation, plus one face for each isolated vertex. -/
noncomputable def numFaces [Finite V] (σ : Equiv.Perm G.Dart) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (G.faceTracing σ))) +
    Nat.card {v : V // ∀ w, ¬ G.Adj v w}

/-- Twice the total genus of the embedding given by the rotation system `σ`, computed with
Euler's formula on each connected component:
$2c - |V| + |E| - |F|$, where $c$ is the number of connected components. -/
noncomputable def twiceGenusOf [Finite V] (σ : Equiv.Perm G.Dart) : ℤ :=
  2 * Nat.card G.ConnectedComponent - Nat.card V + Nat.card G.edgeSet - G.numFaces σ

/-- A finite graph `G` *embeds in the orientable surface of genus `n`* if some rotation system
of `G` gives an embedding of total genus at most `n`. -/
def EmbedsInOrientableSurface [Finite V] (n : ℕ) : Prop :=
  ∃ σ, G.IsRotationSystem σ ∧ G.twiceGenusOf σ ≤ 2 * n

variable {G}

/-- A graph that embeds in the orientable surface of genus `n` also embeds in every orientable
surface of larger genus. -/
theorem EmbedsInOrientableSurface.mono [Finite V] {n m : ℕ} (h : G.EmbedsInOrientableSurface n)
    (hnm : n ≤ m) : G.EmbedsInOrientableSurface m := by
  obtain ⟨σ, hσ, hg⟩ := h
  exact ⟨σ, hσ, hg.trans (by omega)⟩

/-- Sanity check: a graph with no edges embeds in the sphere. Each vertex is its own connected
component and contributes one face. -/
theorem embedsInOrientableSurface_bot [Finite V] :
    (⊥ : SimpleGraph V).EmbedsInOrientableSurface 0 := by
  have hD : IsEmpty (⊥ : SimpleGraph V).Dart := ⟨fun d ↦ d.adj⟩
  refine ⟨1, ⟨fun d ↦ hD.elim d, fun d ↦ hD.elim d⟩, ?_⟩
  have hc : Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V := by
    refine (Nat.card_congr (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk
      ⟨fun a b h ↦ ?_, fun c ↦ ?_⟩)).symm
    · simpa [ConnectedComponent.eq, reachable_bot] using h
    · obtain ⟨v, rfl⟩ := c.exists_rep
      exact ⟨v, rfl⟩
  have hF : (⊥ : SimpleGraph V).numFaces 1 = Nat.card V := by
    simp [numFaces]
  simp [twiceGenusOf, hc, hF]
  omega

end SimpleGraph
