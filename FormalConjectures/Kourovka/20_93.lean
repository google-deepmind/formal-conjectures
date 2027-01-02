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
# Finite-group theorems for (periodic) Shunkov groups

Kourovka Notebook Problem 20.93 asks whether three theorems of finite group theory remain
true for (periodic) Shunkov groups: the Baer--Suzuki theorem, the Burnside--Brauer--Suzuki
theorem, and Glauberman's $Z^*$-theorem.

A group is a Shunkov group if, for every finite subgroup $H$, any two conjugate elements of
prime order in $N_G(H)/H$ generate a finite subgroup. A group is periodic if every element
has finite order. A Sylow $2$-subgroup is a maximal $2$-subgroup. The odd core $O(G)$ is the
largest normal subgroup whose elements all have odd order, when such a subgroup exists.

The Baer--Suzuki theorem says that a $p$-element whose conjugates all generate finite $p$-groups
with it lies in a normal $p$-subgroup. The Burnside--Brauer--Suzuki theorem says that a
group with a nontrivial Sylow $2$-subgroup containing only one involution has a normal
section of order $2$. Glauberman's $Z^*$-theorem says that an involution whose products with
its conjugates all have odd order becomes central modulo $O(G)$.

Following the parenthetical "(periodic)" in the problem statement, the statements
`kourovka_20_93_a`, `kourovka_20_93_b`, and `kourovka_20_93_c` below formalize the periodic
case: they assume that the Shunkov group is periodic. The general (non-periodic) versions
of these questions are not formalized here.

The December 2026 Kourovka Notebook lists Problem 20.93 with no solution comment. The
corresponding statements fail for general periodic groups, but the Shunkov case remains
open.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.93.
- [Ba66] R. Baer, *Engelsche Elemente Noetherscher Gruppen*, Math. Ann. **133** (1957),
  256--270. See also Suzuki, Illinois J. Math. **9** (1965).
- [BS59] R. Brauer and M. Suzuki, *On finite groups of even order whose $2$-Sylow group is a
  quaternion group*, Proc. Nat. Acad. Sci. U.S.A. **45** (1959), 1757--1759.
- [Gl66] G. Glauberman, *Central elements in core-free groups*, J. Algebra **4** (1966),
  403--420.
-/

@[expose] public section

namespace Kourovka.«20.93»

/-- A group is periodic if every element has finite order. -/
def IsPeriodic (G : Type*) [Group G] : Prop :=
  ∀ g : G, IsOfFinOrder g

/-- The quotient of the normalizer of `H` by `H`. -/
abbrev NormalizerQuotient {G : Type*} [Group G] (H : Subgroup G) :=
  Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))

/-- A group is a Shunkov group if, for every finite subgroup `H`, any two conjugate elements
of prime order in the normalizer quotient generate a finite subgroup. -/
def IsShunkov (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, Finite H →
    ∀ x y : NormalizerQuotient H,
      Nat.Prime (orderOf x) → Nat.Prime (orderOf y) →
        (∃ z : NormalizerQuotient H, y = z * x * z⁻¹) →
          Finite (Subgroup.closure ({x, y} : Set (NormalizerQuotient H)))

/-- An element is a `p`-element if its order is a power of `p`. -/
def IsPElement {G : Type*} [Group G] (p : ℕ) (a : G) : Prop :=
  ∃ k : ℕ, a ^ p ^ k = 1

/-- A Sylow `p`-subgroup is a maximal `p`-subgroup. -/
def IsSylowP {G : Type*} [Group G] (p : ℕ) (P : Subgroup G) : Prop :=
  IsPGroup p P ∧ ∀ Q : Subgroup G, IsPGroup p Q → P ≤ Q → P = Q

/-- A subgroup consists of odd-order elements. -/
def IsOddOrderSubgroup {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  ∀ g ∈ N, Odd (orderOf g)

/-- The odd core is a largest normal subgroup of odd-order elements. -/
def IsOddCore {G : Type*} [Group G] (O : Subgroup G) : Prop :=
  O.Normal ∧ IsOddOrderSubgroup O ∧
    ∀ N : Subgroup G, N.Normal → IsOddOrderSubgroup N → N ≤ O

/-- Every finite group is periodic. -/
@[category test, AMS 20]
theorem isPeriodic_of_finite (G : Type*) [Group G] [Finite G] : IsPeriodic G :=
  fun g => isOfFinOrder_of_finite g

/-- Every finite group is a Shunkov group. -/
@[category test, AMS 20]
theorem isShunkov_of_finite (G : Type*) [Group G] [Finite G] : IsShunkov G := by
  intro H _ x y _ _ _
  infer_instance

/-- The identity is not an element of prime order. -/
@[category test, AMS 20]
theorem not_prime_orderOf_one (G : Type*) [Group G] : ¬ Nat.Prime (orderOf (1 : G)) := by
  simp

/-- The trivial subgroup is a $2$-group. -/
@[category test, AMS 20]
theorem isPGroup_bot (G : Type*) [Group G] : IsPGroup 2 (⊥ : Subgroup G) := by
  intro g
  refine ⟨0, ?_⟩
  have : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.2)
  simp [this]

/-- The trivial subgroup is a largest normal subgroup of odd-order elements in the trivial
group. -/
@[category test, AMS 20]
theorem isOddCore_bot : IsOddCore (⊥ : Subgroup PUnit) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro g _
    exact ⟨0, by simp⟩
  · intro N _ _ g _
    exact Subsingleton.elim _ _

/--
Does the Baer--Suzuki theorem hold for (periodic) Shunkov groups? This statement formalizes the periodic case:
it assumes that the group is periodic.
-/
@[category research open, question, AMS 20]
theorem kourovka_20_93_a :
    ∀ (G : Type) [Group G], IsPeriodic G → IsShunkov G →
      ∀ (p : ℕ) (a : G), Nat.Prime p → IsPElement p a →
        (∀ g : G, Finite (Subgroup.closure ({a, g * a * g⁻¹} : Set G)) ∧
          IsPGroup p (Subgroup.closure ({a, g * a * g⁻¹} : Set G))) →
          ∃ N : Subgroup G, N.Normal ∧ IsPGroup p N ∧ a ∈ N := by
  sorry

/--
Does the Burnside--Brauer--Suzuki theorem hold for (periodic) Shunkov groups? This statement formalizes the periodic case:
it assumes that the group is periodic.
-/
@[category research open, question, AMS 20]
theorem kourovka_20_93_b :
    ∀ (G : Type) [Group G], IsPeriodic G → IsShunkov G →
      ∀ P : Subgroup G, IsSylowP 2 P → P ≠ ⊥ →
        (∃! x : G, x ∈ P ∧ orderOf x = 2) →
          ∃ N M : Subgroup G, N.Normal ∧ M.Normal ∧ N ≤ M ∧
            Nat.card (M ⧸ N.subgroupOf M) = 2 := by
  sorry

/--
Does Glauberman's $Z^*$-theorem hold for (periodic) Shunkov groups? This statement formalizes the periodic case:
it assumes that the group is periodic.
-/
@[category research open, question, AMS 20]
theorem kourovka_20_93_c :
    ∀ (G : Type) [Group G], IsPeriodic G → IsShunkov G →
      ∀ i : G, orderOf i = 2 →
        (∀ g : G, Odd (orderOf (g * i * g⁻¹ * i))) →
          ∃ (O : Subgroup G) (hN : O.Normal), IsOddCore O ∧
            ∀ g : G,
              @QuotientGroup.mk' G _ O hN (g * i) =
                @QuotientGroup.mk' G _ O hN (i * g) := by
  sorry

end Kourovka.«20.93»
