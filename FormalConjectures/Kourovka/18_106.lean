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
# Kourovka Problem 18.106

Let $R$ be a group that acts coprimely on the finite group $G$. Let $p$ be a prime,
let $P$ be the unique maximal $R C_G(R)$-invariant $p$-subgroup of $G$, and assume
$C_G(O_p(G)) \le O_p(G)$. If $p > 3$, then $P$ contains a nontrivial characteristic
subgroup that is normal in $G$. Does the same result hold for the primes $2$ and $3$?

*References:*
* P. Flavell, The Kourovka Notebook, Problem 18.106.
-/

@[expose] public section

namespace Kourovka.«18.106»

/-- $O_p(G)$: the join of all normal $p$-subgroups. -/
def opCore (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N}

/-- The fixed-point subgroup of an action of $R$ on $G$. -/
def fixedPoints {R G : Type*} [Group R] [Group G] (φ : R →* MulAut G) : Subgroup G :=
  { carrier := {g | ∀ r : R, φ r g = g}
    mul_mem' := by
      intro a b ha hb r
      simp [ha r, hb r]
    one_mem' := by
      intro r
      simp
    inv_mem' := by
      intro a ha r
      simp [ha r] }

/-- $P$ is invariant under $R$ and under conjugation by $C_G(R)$. -/
def InvariantUnderRC {R G : Type*} [Group R] [Group G]
    (φ : R →* MulAut G) (P : Subgroup G) : Prop :=
  (∀ r : R, ∀ g ∈ P, φ r g ∈ P) ∧
  (∀ c ∈ fixedPoints φ, ∀ g ∈ P, c * g * c⁻¹ ∈ P)

/-- $P$ is a maximal $R C_G(R)$-invariant $p$-subgroup. -/
def MaximalInvariantP {R G : Type*} [Group R] [Group G]
    (φ : R →* MulAut G) (p : ℕ) (P : Subgroup G) : Prop :=
  IsPGroup p P ∧ InvariantUnderRC φ P ∧
    ∀ Q : Subgroup G, IsPGroup p Q → InvariantUnderRC φ Q → P ≤ Q → Q = P

/--
**Kourovka 18.106** (Flavell).

For $p = 2$ or $p = 3$, does the maximal invariant $p$-subgroup contain a nontrivial
characteristic subgroup that is normal in $G$, under the stated hypotheses?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_106 :
    ∀ (R G : Type) (_ : Group R) (_ : Group G) (_ : Finite R) (_ : Finite G)
      (φ : R →* MulAut G),
      Nat.Coprime (Nat.card R) (Nat.card G) →
      ∀ p : ℕ, (p = 2 ∨ p = 3) →
      ∀ P : Subgroup G, MaximalInvariantP φ p P →
        (∀ Q : Subgroup G, MaximalInvariantP φ p Q → Q = P) →
        Subgroup.centralizer (opCore p G : Set G) ≤ opCore p G →
        ∃ C : Subgroup P, C.Characteristic ∧ C ≠ ⊥ ∧
          (C.map P.subtype).Normal := by
  sorry

@[category test, AMS 20]
theorem fixed_one {R G : Type*} [Group R] [Group G] (φ : R →* MulAut G) :
    (1 : G) ∈ fixedPoints φ := by
  intro r
  simp

@[category test, AMS 20]
theorem prime_two : Nat.Prime 2 := Nat.prime_two

@[category test, AMS 20]
theorem prime_three : Nat.Prime 3 := by decide

end Kourovka.«18.106»
