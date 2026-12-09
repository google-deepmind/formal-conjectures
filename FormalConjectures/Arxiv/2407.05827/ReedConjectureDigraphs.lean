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
# An analogue of Reed's conjecture for digraphs

The dichromatic number $\vec\chi(D)$ of a digraph $D$ is the least number of colours needed to
partition $V(D)$ into sets that induce acyclic subdigraphs. A biclique is a set of vertices that
are pairwise joined by arcs in both directions, and $\overleftrightarrow\omega(D)$ is the size of
a largest biclique. Let $\tilde\Delta(D) = \max_v \sqrt{d^+(v) d^-(v)}$. The paper conjectures
that $\vec\chi(D) \le \lceil (\tilde\Delta(D) + 1 + \overleftrightarrow\omega(D)) / 2 \rceil$
for every digraph $D$. For symmetric digraphs this is Reed's conjecture.

*Reference:* [An analogue of Reed's conjecture for digraphs](https://arxiv.org/abs/2407.05827)

**An analogue of Reed's conjecture for digraphs**
by *Ken-ichi Kawarabayashi, Lucas Picasarri-Arrieta*
-/

@[expose] public section

open Finset

namespace Arxiv.«2407.05827»

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set of vertices of the digraph `D` induces an acyclic subdigraph: every nonempty subset
contains a vertex with no out-neighbour inside that subset. -/
def IsAcyclicSet (D : Digraph V) (S : Set V) : Prop :=
  ∀ T : Finset V, ↑T ⊆ S → T.Nonempty → ∃ v ∈ T, ∀ w ∈ T, ¬ D.Adj v w

/-- A biclique: a set of vertices that are pairwise joined by arcs in both directions. -/
def IsBiclique (D : Digraph V) (B : Finset V) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → D.Adj x y

open scoped Classical in
/-- $\overleftrightarrow\omega(D)$: the order of a largest biclique of `D`. -/
noncomputable def bicliqueNumber (D : Digraph V) : ℕ :=
  (univ.filter (fun B : Finset V => IsBiclique D B)).sup Finset.card

open scoped Classical in
/-- $\tilde\Delta(D) = \max_v \sqrt{d^+(v)\, d^-(v)}$. -/
noncomputable def deltaTilde (D : Digraph V) : ℝ :=
  ⨆ v : V, Real.sqrt (((univ.filter (D.Adj v)).card : ℝ) * (univ.filter (fun w => D.Adj w v)).card)

/-- **Conjecture (Kawarabayashi, Picasarri-Arrieta).** Every loopless finite digraph `D` can be
partitioned into at most $\lceil (\tilde\Delta(D) + 1 + \overleftrightarrow\omega(D)) / 2 \rceil$
sets inducing acyclic subdigraphs. -/
@[category research open, AMS 5]
theorem dichromatic_number_le (D : Digraph V) (hD : ∀ v, ¬ D.Adj v v) :
    ∃ c : V → Fin ⌈(deltaTilde D + 1 + bicliqueNumber D) / 2⌉₊,
      ∀ i, IsAcyclicSet D {v | c v = i} := by
  sorry

end Arxiv.«2407.05827»
