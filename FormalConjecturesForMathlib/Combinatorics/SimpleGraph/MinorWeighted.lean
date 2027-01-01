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
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# Graph minors and weighted walk distances

The minor relation via branch sets, and shortest-path distance for a weighted graph.
-/

@[expose] public section

namespace SimpleGraph

/-- The length of a walk with respect to a symmetric edge-length function. -/
def walkLength {V : Type*} {G : SimpleGraph V} (len : V → V → ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => len u v + walkLength len p

/-- Shortest-path distance for a nonnegative symmetric length function. -/
noncomputable def weightedDist {V : Type*} (G : SimpleGraph V) (len : V → V → ℝ)
    (u v : V) : ℝ :=
  sInf {r | ∃ w : G.Walk u v, walkLength len w = r}

/-- `H` is a minor of `G` when its vertices are represented by disjoint connected branch sets. -/
def IsMinor {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ branch : W → Set V,
    (∀ w, (branch w).Nonempty) ∧
      (∀ w, (G.induce (branch w)).Connected) ∧
        (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (branch w₁) (branch w₂)) ∧
          ∀ w₁ w₂, H.Adj w₁ w₂ →
            ∃ v₁ ∈ branch w₁, ∃ v₂ ∈ branch w₂, G.Adj v₁ v₂

/-- The length of a concatenated walk is the sum of the lengths. -/
theorem walkLength_append {V : Type*} {G : SimpleGraph V} (len : V → V → ℝ)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkLength len (p.append q) = walkLength len p + walkLength len q := by
  induction p with
  | nil => simp [walkLength]
  | cons h p ih =>
    simp [walkLength, SimpleGraph.Walk.cons_append, ih]
    ring

/-- A walk of nonnegative lengths has nonnegative length. -/
theorem walkLength_nonneg {V : Type*} {G : SimpleGraph V} {len : V → V → ℝ}
    (hlen : ∀ u v, 0 ≤ len u v) {u v : V} (w : G.Walk u v) :
    0 ≤ walkLength len w := by
  induction w with
  | nil => simp [walkLength]
  | cons h p ih =>
    simp [walkLength]
    exact add_nonneg (hlen _ _) ih

/-- Every graph is a minor of itself. -/
theorem isMinor_self {V : Type*} (G : SimpleGraph V) : IsMinor G G := by
  refine ⟨fun v => {v}, fun v => ⟨v, rfl⟩, ?_, ?_, ?_⟩
  · intro v
    constructor
    · intro x y
      have hx : x = y := Subtype.ext (x.2.trans y.2.symm)
      subst hx
      exact ⟨SimpleGraph.Walk.nil⟩
  · intro v₁ v₂ hne
    exact Set.disjoint_singleton.2 hne
  · intro v₁ v₂ hadj
    exact ⟨v₁, rfl, v₂, rfl, hadj⟩

end SimpleGraph
