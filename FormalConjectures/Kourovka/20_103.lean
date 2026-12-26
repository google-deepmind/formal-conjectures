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
# Conjecture 20.103

by E. I. Timoshenko

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.103
(and Problem 17.104 for the metabelian case).
-/

@[expose] public section

namespace Kourovka.«20.103»

/-- The right-angled Artin group $A(\Gamma)$ associated to a simple graph $\Gamma$ on $V$,
presented by generators $V$ subject to $uv = vu$ whenever $u$ and $v$ are adjacent in $\Gamma$. -/
abbrev RAAG {V : Type*} (Γ : SimpleGraph V) : Type _ :=
  PresentedGroup
    { r : FreeGroup V | ∃ u v : V, Γ.Adj u v ∧
        r = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹ }

/-- The partially commutative soluble group $G_\Gamma$ of derived length $n$ with defining graph
$\Gamma$, defined as the quotient of the right-angled Artin group $A(\Gamma)$ by its $n$-th
derived subgroup $A(\Gamma)^{(n)}$. -/
abbrev PartiallyCommutativeSoluble {V : Type*} (Γ : SimpleGraph V) (n : ℕ) : Type _ :=
  RAAG Γ ⧸ Subgroup.derivedSeries (RAAG Γ) n

/-- A group $G$ is *torsion-free* if no non-identity element has finite order. -/
def IsTorsionFree (G : Type*) [Group G] : Prop :=
  ∀ g : G, ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1

/--
Let $G_\Gamma$ be a partially commutative soluble group of derived length $n \ge 3$ with
defining graph $\Gamma$. Is $G_\Gamma$ a torsion-free group?
-/
@[category research open, AMS 20]
theorem kourovka_20_103 :
    ∀ (V : Type) [Fintype V] (Γ : SimpleGraph V) (n : ℕ),
      3 ≤ n → IsTorsionFree (PartiallyCommutativeSoluble Γ n) := by
  sorry

end Kourovka.«20.103»
