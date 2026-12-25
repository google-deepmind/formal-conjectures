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
# Homomorphic images of nonprincipal ultraproducts of countable families of groups

Kourovka Notebook Problem 21.11 asks whether some or all groups of two sorts can be written
as homomorphic images of nonprincipal ultraproducts of countable families of groups:
infinite finitely generated groups of finite exponent, and the groups of finitely supported
permutations of infinite sets.

A countable family of groups is a sequence $G_n$. An ultrafilter on $\mathbb{N}$ is nonprincipal
when it contains no singleton. The ultraproduct is the quotient of the direct product by the
normal subgroup of sequences that are the identity on a set belonging to the ultrafilter.
A group has finite exponent when some positive integer $n$ satisfies $g^n = 1$ for every
element $g$. A permutation is finitely supported when it moves only finitely many points.

Bergman recorded the question as Question 18. The December 2026 Kourovka Notebook lists
Problem 21.11 with no solution comment. Bergman still records the same question as open in
August 2026. Corson answered the related Question 19 negatively, which removes one proposed
route to a positive answer but does not settle Problem 21.11.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 21.11.
- [Be15] G. M. Bergman, *Homomorphisms on infinite direct products of groups, rings and
  monoids*, Pacific J. Math. **274** (2015), 451--495. Question 18.
- [Be26] G. M. Bergman, *Some questions for possible submission to the next Kourovka
  notebook*, arXiv:1904.04298v2, 2026. Question 6.
- [Co25] S. M. Corson, *On homomorphic images of ultraproducts*, J. Algebra **681** (2025),
  306--317.
-/

@[expose] public section

open Filter

namespace UltraproductHomomorphicImages

/-- An ultrafilter on $\mathbb{N}$ is nonprincipal if it contains no singleton. -/
def IsNonprincipal (U : Ultrafilter ℕ) : Prop :=
  ∀ n : ℕ, ({n} : Set ℕ) ∉ (U : Filter ℕ)

/-- A sequence is eventually the identity along $U$ if it equals the identity on a set in $U$. -/
def IsEventuallyOne (G : ℕ → Type*) [∀ n, Group (G n)] (U : Ultrafilter ℕ)
    (f : ∀ n, G n) : Prop :=
  ∀ᶠ n in (U : Filter ℕ), f n = 1

/-- The sequences that are eventually the identity form a normal subgroup of the direct product. -/
def ultraproductKernel (G : ℕ → Type*) [∀ n, Group (G n)] (U : Ultrafilter ℕ) :
    Subgroup (∀ n, G n) where
  carrier := {f | IsEventuallyOne G U f}
  mul_mem' := by
    intro f g hf hg
    exact (hf.and hg).mono fun n hn => by simp [hn.1, hn.2]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := by
    intro f hf
    exact hf.mono fun n hn => by simp [hn]

instance ultraproductKernel_normal (G : ℕ → Type*) [∀ n, Group (G n)] (U : Ultrafilter ℕ) :
    (ultraproductKernel G U).Normal where
  conj_mem f hf g := by
    change IsEventuallyOne G U (g * f * g⁻¹)
    exact hf.mono fun n hn => by simp [Pi.mul_apply, Pi.inv_apply, hn]

/-- The ultraproduct of a countable family of groups along an ultrafilter on $\mathbb{N}$. -/
abbrev Ultraproduct (G : ℕ → Type*) [∀ n, Group (G n)] (U : Ultrafilter ℕ) :=
  (∀ n, G n) ⧸ ultraproductKernel G U

/-- A group is a homomorphic image of a nonprincipal ultraproduct of a countable family of
groups if some such ultraproduct admits a surjective homomorphism onto it. -/
def IsHomImageOfNonprincipalUltraproduct (B : Type*) [Group B] : Prop :=
  ∃ (G : ℕ → Type) (_ : ∀ n, Group (G n)) (U : Ultrafilter ℕ),
    IsNonprincipal U ∧ ∃ φ : Ultraproduct G U →* B, Function.Surjective φ

/-- A group has finite exponent if some positive integer annihilates every element. -/
def HasFiniteExponent (G : Type*) [Group G] : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ g : G, g ^ n = 1

/-- A permutation is finitely supported if it moves only finitely many points. -/
def IsFinitelySupported {X : Type*} (σ : Equiv.Perm X) : Prop :=
  {x : X | σ x ≠ x}.Finite

/-- The group of finitely supported permutations of a set. -/
def finitaryPermGroup (X : Type*) : Subgroup (Equiv.Perm X) where
  carrier := {σ | IsFinitelySupported σ}
  mul_mem' := by
    intro σ τ hσ hτ
    refine (hσ.union hτ).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, Equiv.Perm.mul_apply] at hx
    by_cases hτx : τ x = x
    · left
      simpa [hτx] using hx
    · right
      exact hτx
  one_mem' := by
    change IsFinitelySupported (1 : Equiv.Perm X)
    simp [IsFinitelySupported]
  inv_mem' := by
    intro σ hσ
    change {x : X | σ⁻¹ x ≠ x}.Finite
    have hset : {x : X | σ⁻¹ x ≠ x} = {x : X | σ x ≠ x} := by
      ext x
      constructor
      · intro h hx
        apply h
        calc σ⁻¹ x = σ⁻¹ (σ x) := by rw [hx]
          _ = x := Equiv.symm_apply_apply σ x
      · intro h hx
        apply h
        calc σ x = σ (σ⁻¹ x) := by rw [hx]
          _ = x := Equiv.apply_symm_apply σ x
    rwa [hset]

/-- The identity sequence is eventually the identity. -/
@[category test, AMS 20]
theorem isEventuallyOne_one (G : ℕ → Type*) [∀ n, Group (G n)] (U : Ultrafilter ℕ) :
    IsEventuallyOne G U 1 :=
  Eventually.of_forall fun _ => rfl

/-- Every finite group has finite exponent. -/
@[category test, AMS 20]
theorem hasFiniteExponent_of_finite (G : Type*) [Group G] [Finite G] : HasFiniteExponent G :=
  ⟨Nat.card G, Nat.card_pos, fun _ => pow_card_eq_one'⟩

/-- The identity permutation is finitely supported. -/
@[category test, AMS 20]
theorem isFinitelySupported_one (X : Type*) : IsFinitelySupported (1 : Equiv.Perm X) := by
  simp [IsFinitelySupported]

/-- A principal ultrafilter is not nonprincipal. -/
@[category test, AMS 20]
theorem not_isNonprincipal_pure (n : ℕ) : ¬ IsNonprincipal (pure n) := by
  intro h
  exact h n (by simp)

/-- The trivial group is a homomorphic image of every ultraproduct of a countable family. -/
@[category test, AMS 20]
theorem isHomImage_punit (G : ℕ → Type*) [∀ n, Group (G n)] (U : Ultrafilter ℕ) :
    ∃ φ : Ultraproduct G U →* PUnit, Function.Surjective φ :=
  ⟨1, fun _ => ⟨1, rfl⟩⟩

/--
Can some infinite finitely generated group of finite exponent be written as a homomorphic
image of a nonprincipal ultraproduct of a countable family of groups?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_11_a_some :
    ∃ (G : Type) (_ : Group G),
      Group.FG G ∧ Infinite G ∧ HasFiniteExponent G ∧
        IsHomImageOfNonprincipalUltraproduct G := by
  sorry

/--
Can every infinite finitely generated group of finite exponent be written as a homomorphic
image of a nonprincipal ultraproduct of a countable family of groups?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_11_a_all :
    ∀ (G : Type) [Group G],
      Group.FG G → Infinite G → HasFiniteExponent G →
        IsHomImageOfNonprincipalUltraproduct G := by
  sorry

/--
Can the group of finitely supported permutations of some infinite set be written as a
homomorphic image of a nonprincipal ultraproduct of a countable family of groups?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_11_b_some :
    ∃ (X : Type) (_ : Infinite X),
      IsHomImageOfNonprincipalUltraproduct (finitaryPermGroup X) := by
  sorry

/--
Can the group of finitely supported permutations of every infinite set be written as a
homomorphic image of a nonprincipal ultraproduct of a countable family of groups?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_11_b_all :
    ∀ (X : Type) [Infinite X],
      IsHomImageOfNonprincipalUltraproduct (finitaryPermGroup X) := by
  sorry

end UltraproductHomomorphicImages
