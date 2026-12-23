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
# Classes of finite groups and conjugacy-class generation

Kourovka Notebook Problem 20.81 asks whether there exists a class $\mathfrak{X}$ of finite groups
with the following properties.

1. $\mathfrak{X}$ is closed under subgroups and homomorphic images.
2. If $M$ and $N$ are normal $\mathfrak{X}$-subgroups of an arbitrary group, then $MN$ is an
   $\mathfrak{X}$-group.
3. For every positive integer $n$, some finite group has a conjugacy class $D$ such that any $n$
   elements of $D$ generate an $\mathfrak{X}$-subgroup, while $\langle D\rangle$ is not an
   $\mathfrak{X}$-group.

A class of groups is understood to be closed under isomorphism. Revin proved that no class
satisfying (1)–(3) is also closed under extensions. The December 2026 Kourovka Notebook lists
Problem 20.81 with no solution comment for the unrestricted question.

*References:*
- [Gou21] N. Gordeev, F. Grunewald, B. Kunyavskiĭ and E. Plotkin, *Baer–Suzuki theorem for the
  $\pi$-radical*, 2021. arXiv:1911.11939.
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.81.
- [Rev25] D. O. Revin, *The Baer–Suzuki width of a complete class of finite groups is finite*,
  Algebra i Analiz **37** (2025), 141–176. English translation: St. Petersburg Math. J. **37**
  (2026), 107–131.
-/

@[expose] public section

open scoped Pointwise

namespace ConjugacyClassGroupClasses

/-- A class of finite groups is a membership predicate on finite groups. -/
abbrev FiniteGroupClass :=
  ∀ (G : Type) [Group G] [Finite G], Prop

/-- A class of finite groups is closed under isomorphism. -/
def IsoClosed (X : FiniteGroupClass) : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
    Nonempty (G ≃* H) → X G → X H

/-- A class of finite groups is closed under subgroups. -/
def ClosedUnderSubgroups (X : FiniteGroupClass) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], X G → ∀ H : Subgroup G, X (↥H)

/-- A class of finite groups is closed under homomorphic images. -/
def ClosedUnderHomomorphicImages (X : FiniteGroupClass) : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H), Function.Surjective f → X G → X H

/-- The join of two finite normal subgroups is finite. -/
@[category API, AMS 20]
lemma finite_sup_of_finite {G : Type*} [Group G] (M N : Subgroup G)
    [M.Normal] [N.Normal] [Finite M] [Finite N] : Finite (M ⊔ N : Subgroup G) := by
  have hcoe : (↑(M ⊔ N) : Set G) = (M : Set G) * (N : Set G) :=
    Subgroup.coe_mul_of_left_le_normalizer_right M N Subgroup.le_normalizer_of_normal
  let f : M × N → (M ⊔ N : Subgroup G) := fun p =>
    ⟨p.1.1 * p.2.1, by
      change p.1.1 * p.2.1 ∈ (↑(M ⊔ N) : Set G)
      rw [hcoe]
      exact ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  refine Finite.of_surjective f ?_
  intro x
  have hx : (x : G) ∈ (M : Set G) * (N : Set G) := by
    rw [← hcoe]
    exact x.2
  obtain ⟨m, hm, n, hn, hmn⟩ := hx
  exact ⟨(⟨m, hm⟩, ⟨n, hn⟩), Subtype.ext hmn⟩

/-- The product of two normal $\mathfrak{X}$-subgroups of an arbitrary group is an
$\mathfrak{X}$-group. The join is finite by `finite_sup_of_finite`. -/
def ClosedUnderNormalProducts (X : FiniteGroupClass) : Prop :=
  ∀ (G : Type) [Group G] (M N : Subgroup G) [M.Normal] [N.Normal]
    [Finite M] [Finite N] [Finite (M ⊔ N : Subgroup G)],
    X (↥M) → X (↥N) → X (↥(M ⊔ N))

/-- The conjugacy class of an element. -/
def conjugacyClass {G : Type*} [Group G] (x : G) : Set G :=
  {y | IsConj x y}

/-- For every positive integer $n$, some finite group has a conjugacy class $D$ such that any $n$
elements of $D$ generate an $\mathfrak{X}$-subgroup, while $\langle D\rangle$ is not an
$\mathfrak{X}$-group. -/
def HasUnboundedConjugacyGeneration (X : FiniteGroupClass) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (x : G),
      (∀ xs : Fin n → G, (∀ i, xs i ∈ conjugacyClass x) →
        X (↥(Subgroup.closure (Set.range xs)))) ∧
      ¬ X (↥(Subgroup.closure (conjugacyClass x)))

/-- The class of all finite groups is closed under isomorphism. -/
@[category test, AMS 20]
theorem isoClosed_allFiniteGroups :
    IsoClosed (fun _ _ _ => True) :=
  fun _ _ _ _ _ _ _ _ => trivial

/-- The class of all finite groups is closed under subgroups. -/
@[category test, AMS 20]
theorem closedUnderSubgroups_allFiniteGroups :
    ClosedUnderSubgroups (fun _ _ _ => True) :=
  fun _ _ _ _ _ => trivial

/-- The class of all finite groups is closed under homomorphic images. -/
@[category test, AMS 20]
theorem closedUnderHomomorphicImages_allFiniteGroups :
    ClosedUnderHomomorphicImages (fun _ _ _ => True) :=
  fun _ _ _ _ _ _ _ _ _ => trivial

/-- The class of all finite groups is closed under products of normal subgroups. -/
@[category test, AMS 20]
theorem closedUnderNormalProducts_allFiniteGroups :
    ClosedUnderNormalProducts (fun _ _ _ => True) :=
  fun _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- The class of all finite groups does not satisfy the conjugacy-generation condition, because
the subgroup generated by a conjugacy class is finite. -/
@[category test, AMS 20]
theorem not_hasUnboundedConjugacyGeneration_allFiniteGroups :
    ¬ HasUnboundedConjugacyGeneration (fun _ _ _ => True) := by
  intro h
  obtain ⟨G, _, _, x, _, hD⟩ := h 1 le_rfl
  exact hD trivial

/--
Kourovka Notebook Problem 20.81. Does there exist a class of finite groups that is closed under
isomorphism, subgroups, and homomorphic images, closed under products of normal members, and
such that for every positive integer $n$ some finite group has a conjugacy class $D$ for which
any $n$ elements of $D$ generate an $\mathfrak{X}$-subgroup, while $\langle D\rangle$ is not an
$\mathfrak{X}$-group?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_81 :
    ∃ X : FiniteGroupClass,
      IsoClosed X ∧
      ClosedUnderSubgroups X ∧
      ClosedUnderHomomorphicImages X ∧
      ClosedUnderNormalProducts X ∧
      HasUnboundedConjugacyGeneration X := by
  sorry

end ConjugacyClassGroupClasses
