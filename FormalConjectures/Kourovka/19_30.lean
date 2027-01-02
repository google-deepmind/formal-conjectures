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
# Problem 19.30

by M. Foroudi Ghasemabadi and A. Iranmanesh

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.30.
-/

@[expose] public section

namespace Kourovka.«19.30»

open CategoryTheory

/--
An element $g$ of a finite group $G$ is vanishing if $\chi(g) = 0$ for some irreducible complex
character $\chi$ of $G$. An irreducible character is the character of a simple object of
`FDRep ℂ G`.
-/
def IsVanishing {G : Type} [Group G] (g : G) : Prop :=
  ∃ V : FDRep ℂ G, Simple V ∧ V.character g = 0

/-- The set of orders of the vanishing elements of $G$. -/
def vanishingOrders (G : Type) [Group G] : Set ℕ :=
  {n | ∃ g : G, IsVanishing g ∧ orderOf g = n}

/-- A simple representation is nonzero, so its degree $\chi(1)$ is positive. -/
@[category API, AMS 20]
theorem finrank_pos_of_simple {G : Type} [Group G] (V : FDRep ℂ G) [Simple V] :
    0 < Module.finrank ℂ V := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ V) with h | h
  · exfalso
    apply Simple.not_isZero V
    have : Subsingleton V := Module.finrank_zero_iff.mp h
    rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero]
    ext x
    exact Subsingleton.elim _ _
  · exact h

/-- The identity element is not vanishing, since $\chi(1)$ is the degree, which is positive. -/
@[category test, AMS 20]
theorem not_isVanishing_one (G : Type) [Group G] : ¬ IsVanishing (1 : G) := by
  rintro ⟨V, hV, h⟩
  rw [FDRep.char_one] at h
  have := finrank_pos_of_simple V
  exact this.ne' (by exact_mod_cast h)

/-- The order $1$ is not the order of a vanishing element. -/
@[category test, AMS 20]
theorem one_notMem_vanishingOrders (G : Type) [Group G] : 1 ∉ vanishingOrders G := by
  rintro ⟨g, hg, horder⟩
  exact not_isVanishing_one G (orderOf_eq_one_iff.mp horder ▸ hg)

/--
An element $g$ of a finite group $G$ is said to be vanishing if $\chi(g) = 0$ for some
irreducible complex character $\chi \in \operatorname{Irr}(G)$. Must a finite group and a finite
simple group be isomorphic if they have equal orders and the same set of orders of vanishing
elements?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_30 :
    ∀ (G : Type) (_ : Group G) (_ : Finite G) (S : Type) (_ : Group S) (_ : Finite S),
      IsSimpleGroup S → Nat.card G = Nat.card S → vanishingOrders G = vanishingOrders S →
        Nonempty (G ≃* S) := by
  sorry

end Kourovka.«19.30»
