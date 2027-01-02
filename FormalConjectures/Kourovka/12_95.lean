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
# Problem 12.95

by A. Shalev

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 12.95.
-/

@[expose] public section

namespace Kourovka.«12.95»

/-- A topological group is a pro-$p$ group if it is compact, Hausdorff and totally disconnected,
and every open normal subgroup has index a power of $p$. -/
def IsProPGroup (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
    ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ k : ℕ, N.index = p ^ k

/--
Let $G$ be a finitely generated pro-$p$ group. Suppose there are $g_1, \ldots, g_n \in G$, an open
subgroup $H$ of $G$, and a non-trivial word $w$ such that $w(a_1, \ldots, a_n) = 1$ whenever
$a_i \in g_i H$ for every $i$. Does $G$ satisfy some non-trivial identity?

Finite generation is topological. Words are elements of abstract free groups. A positive answer
is known for finitely generated linear groups (M. Larsen, A. Shalev, 2016).
-/
@[category research open, question, AMS 20]
theorem kourovka_12_95 :
    ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
      IsProPGroup p G →
      (∃ s : Finset G, (Subgroup.closure (s : Set G)).topologicalClosure = ⊤) →
      ∀ (n : ℕ) (g : Fin n → G) (H : Subgroup G), IsOpen (H : Set G) →
        (∃ w : FreeGroup (Fin n), w ≠ 1 ∧
          ∀ a : Fin n → G, (∀ i, ∃ h ∈ H, a i = g i * h) → FreeGroup.lift a w = 1) →
        ∃ (m : ℕ) (w : FreeGroup (Fin m)), w ≠ 1 ∧
          ∀ a : Fin m → G, FreeGroup.lift a w = 1 := by
  sorry

/-- An identity of a group is also a coset identity, for the subgroup consisting of the whole
group. -/
@[category test, AMS 20]
theorem cosetIdentity_of_identity {G : Type*} [Group G] {n : ℕ} (w : FreeGroup (Fin n))
    (hw : ∀ a : Fin n → G, FreeGroup.lift a w = 1) (g : Fin n → G) :
    ∀ a : Fin n → G, (∀ i, ∃ h ∈ (⊤ : Subgroup G), a i = g i * h) →
      FreeGroup.lift a w = 1 := by
  intro a _
  exact hw a

end Kourovka.«12.95»
