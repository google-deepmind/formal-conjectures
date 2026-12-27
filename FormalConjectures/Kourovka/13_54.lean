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
# Problem 13.54

by A. I. Sozutov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.54.
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 6.55, for the definition
  of a Frobenius group.
-/

@[expose] public section

namespace Kourovka.«13.54»

/-- Following Problem 6.55, $G$ is a *Frobenius group* with kernel $F$ and complement $H$ if
$G = F \rtimes H$, $H \cap H^g = 1$ for every $g \in G \setminus H$, and
$F \setminus \{1\} = G \setminus \bigcup_{g \in G} H^g$, and the complement $H$ is proper
(equivalently, the kernel $F$ is nontrivial). Without the properness requirement, $F = \bot$ and
$H = \top$ would make every group a Frobenius group with itself as complement. -/
def IsFrobenius {G : Type*} [Group G] (F H : Subgroup G) : Prop :=
  F.Normal ∧ F.IsComplement' H ∧
    (∀ g : G, g ∉ H → H ⊓ H.map (MulAut.conj g).toMonoidHom = ⊥) ∧
    Set.diff (F : Set G) {1} = (⋃ g : G, (H.map (MulAut.conj g).toMonoidHom : Set G))ᶜ ∧
    H ≠ ⊤

/--
(a) Is it true that, for every sufficiently large prime $p$, every finite $p$-group is isomorphic
to a complement in some Frobenius group?

The Frobenius group is not required to be finite, in accordance with the definition in
Problem 6.55.

The complement is required to be proper, so the trivial decomposition $F = \bot$, $H = \top$
does not count. The trivial $p$-group is then excluded as a complement, which is harmless for the
existence question.
-/
@[category research open, question, AMS 20]
theorem kourovka_13_54a :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
      ∀ (P : Type) [Group P], Finite P → IsPGroup p P →
        ∃ (G : Type) (_ : Group G) (F H : Subgroup G),
          IsFrobenius F H ∧ Nonempty (H ≃* P) := by
  sorry

/-- The kernel and the complement of a Frobenius group intersect trivially. -/
@[category test, AMS 20]
theorem IsFrobenius.inf_eq_bot {G : Type*} [Group G] {F H : Subgroup G}
    (h : IsFrobenius F H) : F ⊓ H = ⊥ := by
  exact h.2.1.disjoint.eq_bot

end Kourovka.«13.54»
