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
# Problem 21.127

by I. Soroko

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.127
(with definitions from Problem 18.40).
-/

@[expose] public section

namespace Kourovka.«21.127»

/--
The right-angled Artin group $A(\Gamma)$ associated to a simple graph $\Gamma$ on vertex set $V$:
the group presented by generators $V$ and commutation relators $[u, v] = u v u^{-1} v^{-1}$ for
each edge $\{u, v\}$ of $\Gamma$.
-/
def RightAngledArtinGroup {V : Type*} (Γ : SimpleGraph V) : Type _ :=
  PresentedGroup {r : FreeGroup V | ∃ u v : V, Γ.Adj u v ∧
    r = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹}

instance {V : Type*} (Γ : SimpleGraph V) : Group (RightAngledArtinGroup Γ) :=
  inferInstanceAs (Group (PresentedGroup _))

/--
Let $G$ be a right-angled Artin group. Is the stable commutator length $\operatorname{scl}(g)$ a
rational number for every $g \in [G, G]$?

It is enough to consider finite graphs $\Gamma$. Every element $g$ of $A(\Gamma)$ is a word in
finitely many generators, so it lies in the subgroup $A(\Gamma')$ induced by the finite induced
subgraph $\Gamma'$ on those generators. Sending the remaining generators to the identity gives a
retraction $A(\Gamma) \to A(\Gamma')$. Both the inclusion and the retraction send commutators to
commutators and fix $g$ and its powers, so they preserve the commutator lengths
$\operatorname{cl}(g^n)$ and hence $\operatorname{scl}(g)$.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_127 :
    ∀ (V : Type) (_ : Finite V) (Γ : SimpleGraph V) (g : RightAngledArtinGroup Γ),
      g ∈ commutator (RightAngledArtinGroup Γ) →
      ∃ q : ℚ, stableCommutatorLength g = (q : ℝ) := by
  sorry

/-- The identity element has commutator length $0$. -/
@[category test, AMS 20]
theorem commutatorLength_one (G : Type*) [Group G] : commutatorLength (1 : G) = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨[], by simp⟩)

/-- Any single commutator has commutator length at most $1$. -/
@[category test, AMS 20]
theorem commutatorLength_commutator_le_one {G : Type*} [Group G] (a b : G) :
    commutatorLength (a * b * a⁻¹ * b⁻¹) ≤ 1 := by
  refine Nat.sInf_le ⟨[a * b * a⁻¹ * b⁻¹], rfl, fun x hx => ?_, by simp⟩
  rw [List.mem_singleton] at hx
  exact hx ▸ commutator_mem_commutatorSet a b

end Kourovka.«21.127»
