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
# Problem 14.41

by A. N. Zubkov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.41.
- A. Lubotzky and M. Shusterman,
  [Nonabelian free pro-$p$ groups are not linear of degree two](https://arxiv.org/abs/2612.34583).
-/

@[expose] public section

namespace Kourovka.«14.41»

/-- The $i$-th lower central factor $\gamma_{i+1}(G)/\gamma_{i+2}(G)$ of a group $G$.
Mathlib's lower central series starts at index $0$ with the whole group. -/
abbrev LowerCentralFactor (G : Type*) [Group G] (i : ℕ) : Type _ :=
  let L := (⊤ : Subgroup G).lowerCentralSeries
  L i ⧸ (L (i + 1)).subgroupOf (L i)

/-- A group $G$ is *para-free* if all factors of its lower central series are isomorphic to the
corresponding lower central factors of some free group, and the intersection of all terms of its
lower central series is trivial. -/
def IsParafree (G : Type) [Group G] : Prop :=
  (∃ X : Type, ∀ i : ℕ,
    Nonempty (LowerCentralFactor G i ≃* LowerCentralFactor (FreeGroup X) i)) ∧
  (⨅ i : ℕ, (⊤ : Subgroup G).lowerCentralSeries i) = ⊥

/--
A group $G$ is said to be para-free if all factors $\gamma_i(G)/\gamma_{i+1}(G)$ of its lower
central series are isomorphic to the corresponding lower central factors of some free group, and
$\bigcap_{i=1}^{\infty} \gamma_i(G) = 1$. Is an arbitrary para-free group representable by
matrices over a commutative-associative ring with $1$?

Representable means that there is an injective homomorphism into $\mathrm{GL}_d(R)$ for some
finite $d$ and some commutative ring $R$ with identity.
-/
@[category research open, question, AMS 20]
theorem kourovka_14_41 :
    ∀ (G : Type) [Group G], IsParafree G →
      ∃ (R : Type) (_ : CommRing R) (d : ℕ) (φ : G →* GL (Fin d) R),
        Function.Injective φ := by
  sorry

/-- Every free group whose lower central series has trivial intersection is para-free. -/
@[category test, AMS 20]
theorem isParafree_freeGroup (X : Type)
    (h : (⨅ i : ℕ, (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries i) = ⊥) :
    IsParafree (FreeGroup X) :=
  ⟨⟨X, fun _ => ⟨MulEquiv.refl _⟩⟩, h⟩

end Kourovka.«14.41»
