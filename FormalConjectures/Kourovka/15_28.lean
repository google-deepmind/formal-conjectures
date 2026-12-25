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
# Problem 15.28

by Ya. G. Berkovich

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.28.
-/

@[expose] public section

open scoped Pointwise

namespace Kourovka.«15.28»

/--
Suppose that a finite $p$-group $G$ is the product of two subgroups: $G = AB$.

a) Is the exponent of $G$ bounded in terms of the exponents of $A$ and $B$?

"Bounded in terms of the exponents of $A$ and $B$" means that there is a function $f$ of two
arguments, the same for all $p$ and all such $G$, $A$, $B$, with
$\exp G \leqslant f(\exp A, \exp B)$.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_28.parts.a :
    ∃ f : ℕ → ℕ → ℕ, ∀ (p : ℕ), p.Prime → ∀ (G : Type) (_ : Group G), Finite G →
      IsPGroup p G → ∀ A B : Subgroup G, (A : Set G) * (B : Set G) = Set.univ →
        Monoid.exponent G ≤ f (Monoid.exponent A) (Monoid.exponent B) := by
  sorry

/--
Suppose that a finite $p$-group $G$ is the product of two subgroups: $G = AB$.

b) Is the exponent of $G$ bounded if $A$ and $B$ are groups of exponent $p$?

The bound may depend on $p$: there is a function $f$ such that $\exp G \leqslant f(p)$ whenever
$A$ and $B$ have exponent $p$.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_28.parts.b :
    ∃ f : ℕ → ℕ, ∀ (p : ℕ), p.Prime → ∀ (G : Type) (_ : Group G), Finite G →
      IsPGroup p G → ∀ A B : Subgroup G, (A : Set G) * (B : Set G) = Set.univ →
        Monoid.exponent A = p → Monoid.exponent B = p → Monoid.exponent G ≤ f p := by
  sorry

/-- The exponent of a subgroup is at most the exponent of the ambient finite group. -/
@[category API, AMS 20]
theorem exponent_subgroup_le {G : Type*} [Group G] [Finite G] (A : Subgroup G) :
    Monoid.exponent A ≤ Monoid.exponent G := by
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := G)))
  rw [Monoid.exponent_dvd]
  intro a
  rw [← Subgroup.orderOf_coe a]
  exact Monoid.order_dvd_exponent _

/--
Sanity check for both parts: if $G = AB$ and $B$ is trivial, then $A = G$, so the exponent of
$G$ equals the exponent of $A$ and is bounded by $\max(\exp A, \exp B)$.
-/
@[category test, AMS 20]
theorem exponent_eq_of_right_eq_bot {G : Type*} [Group G] [Finite G] (A B : Subgroup G)
    (hAB : (A : Set G) * (B : Set G) = Set.univ) (hB : B = ⊥) :
    Monoid.exponent G = Monoid.exponent A := by
  have hA : A = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hg : g ∈ (A : Set G) * (B : Set G) := by rw [hAB]; exact Set.mem_univ g
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    have hb1 : b = 1 := by
      have hb' : b ∈ (⊥ : Subgroup G) := hB ▸ hb
      exact Subgroup.mem_bot.mp hb'
    rw [hb1]
    change a * 1 ∈ A
    rw [mul_one]
    exact ha
  subst hA
  exact Monoid.exponent_eq_of_mulEquiv Subgroup.topEquiv.symm

/--
Sanity check: for the cyclic group of order $4$, written as the product of itself and the trivial
subgroup, the exponent is $4$.
-/
@[category test, AMS 20]
theorem cyclic_four_exponent : Monoid.exponent (Multiplicative (ZMod 4)) = 4 := by
  rw [IsCyclic.exponent_eq_card]
  rw [Nat.card_eq_fintype_card]; rfl

end Kourovka.«15.28»
