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
# Unique product groups and locally invariant orders

Kourovka Notebook Problem 21.34 asks whether there exists a unique product group that is not
locally invariant orderable.

A group $G$ is a unique product group if, for any nonempty finite subsets $A$ and $B$ of $G$,
some element of $G$ can be written uniquely as $ab$ with $a\in A$ and $b\in B$. A group $G$ is
locally invariant orderable if it admits a partial order $<$ such that for all $g,h\in G$ with
$h\neq 1$, either $gh>g$ or $gh^{-1}>g$. Equivalently, either $g<gh$ or $g<gh^{-1}$. The
order is formalized as a strict partial order, which matches the use of $<$ in the notebook.

Linnell and Morris proved that a group admitting a locally invariant partial order also admits a
locally invariant total order. Thus the partial-order and total-order readings of local
invariance define the same class of groups. The December 2026 Kourovka Notebook lists
Problem 21.34 with no solution comment. The related question whether every unique product group
is left-orderable was answered negatively by Dunfield.

*References:*
- [BCT22] I. Ba, A. Clay and I. Thompson, *The number of locally invariant orderings of a
  group*, 2022. arXiv:2204.00766.
- [DNR16] N. Dunfield, Appendix B in S. Kionke and J. Raimbault, *On geometric aspects of
  diffuse groups*, Doc. Math. **21** (2016), 873–915.
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 21.34.
- [LM14] P. Linnell and D. W. Morris, *Amenable groups with a locally invariant order are
  locally indicable*, Groups Geom. Dyn. **8** (2014), 467–478.
-/

@[expose] public section

namespace UniqueProductLocallyInvariantOrder

/-- A group has the unique product property if every pair of nonempty finite subsets has a
product with a unique representation. -/
def IsUniqueProductGroup (G : Type*) [Group G] : Prop :=
  ∀ A B : Finset G, A.Nonempty → B.Nonempty →
    ∃ g : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 * p.2 = g

/-- A strict partial order is an irreflexive transitive relation. -/
def IsStrictPartialOrder {G : Type*} (lt : G → G → Prop) : Prop :=
  (∀ g, ¬ lt g g) ∧ ∀ a b c, lt a b → lt b c → lt a c

/-- A locally invariant order is a strict partial order such that, for every $g$ and every
$h\neq 1$, either $g<gh$ or $g<gh^{-1}$. -/
def IsLocallyInvariantOrder {G : Type*} [Group G] (lt : G → G → Prop) : Prop :=
  IsStrictPartialOrder lt ∧ ∀ g h : G, h ≠ 1 → lt g (g * h) ∨ lt g (g * h⁻¹)

/-- A group is locally invariant orderable if it admits a locally invariant order. -/
def IsLocallyInvariantOrderable (G : Type*) [Group G] : Prop :=
  ∃ lt : G → G → Prop, IsLocallyInvariantOrder lt

/-- The trivial group is a unique product group. -/
@[category test, AMS 20]
theorem isUniqueProductGroup_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsUniqueProductGroup G := by
  intro A B hA hB
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨a * b, ⟨(a, b), ⟨ha, hb, rfl⟩, ?_⟩⟩
  intro p hp
  exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The trivial group is locally invariant orderable. -/
@[category test, AMS 20]
theorem isLocallyInvariantOrderable_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsLocallyInvariantOrderable G := by
  refine ⟨fun _ _ => False, ⟨fun _ h => h, fun _ _ _ h _ => h.elim⟩, ?_⟩
  intro g h hh
  exact (hh (Subsingleton.elim h 1)).elim

/-- A group with a non-identity element of order dividing $2$ is not a unique product group. -/
@[category test, AMS 20]
theorem not_isUniqueProductGroup_of_sq_eq_one {G : Type*} [Group G] [DecidableEq G] {a : G}
    (ha : a ≠ 1) (ha2 : a * a = 1) : ¬ IsUniqueProductGroup G := by
  intro hUP
  let A : Finset G := {1, a}
  obtain ⟨g, p, hp, huniq⟩ := hUP A A ⟨1, by simp [A]⟩ ⟨1, by simp [A]⟩
  have hp1 : p.1 = 1 ∨ p.1 = a := by simpa [A] using hp.1
  have hp2 : p.2 = 1 ∨ p.2 = a := by simpa [A] using hp.2.1
  rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
  · have hg : g = 1 := by simp [← hp.2.2, h1, h2]
    have haa : a * a = g := by simp [ha2, hg]
    have heq := huniq (a, a) ⟨by simp [A], by simp [A], haa⟩
    exact ha (by simpa [h1] using congrArg Prod.fst heq)
  · have hg : g = a := by simp [← hp.2.2, h1, h2]
    have ha1 : a * 1 = g := by simp [hg]
    have heq := huniq (a, 1) ⟨by simp [A], by simp [A], ha1⟩
    exact ha (by simpa [h1] using congrArg Prod.fst heq)
  · have hg : g = a := by simp [← hp.2.2, h1, h2]
    have h1a : (1 : G) * a = g := by simp [hg]
    have heq := huniq (1, a) ⟨by simp [A], by simp [A], h1a⟩
    exact ha (by simpa [h1] using (congrArg Prod.fst heq).symm)
  · have hg : g = 1 := by simp [← hp.2.2, h1, h2, ha2]
    have h11 : (1 : G) * 1 = g := by simp [hg]
    have heq := huniq (1, 1) ⟨by simp [A], by simp [A], h11⟩
    exact ha (by simpa [h1] using (congrArg Prod.fst heq).symm)

/-- The usual order on the infinite cyclic group is a locally invariant order. -/
@[category test, AMS 20]
theorem isLocallyInvariantOrderable_multiplicative_int :
    IsLocallyInvariantOrderable (Multiplicative ℤ) := by
  refine ⟨fun x y => Multiplicative.toAdd x < Multiplicative.toAdd y, ?_, ?_⟩
  · exact ⟨fun _ => lt_irrefl _, fun _ _ _ => lt_trans⟩
  · intro g h hh
    have hne : Multiplicative.toAdd h ≠ 0 := by
      intro hz
      exact hh (Multiplicative.toAdd.injective (by simpa using hz))
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · right
      change Multiplicative.toAdd g < Multiplicative.toAdd g + Multiplicative.toAdd h⁻¹
      have : 0 < Multiplicative.toAdd h⁻¹ := by
        simpa using neg_pos.mpr hneg
      linarith
    · left
      change Multiplicative.toAdd g < Multiplicative.toAdd g + Multiplicative.toAdd h
      linarith

/-- Every pair of singletons has a unique product. -/
@[category test, AMS 20]
theorem unique_product_singleton {G : Type*} [Group G] (a b : G) :
    ∃! p : G × G, p.1 ∈ ({a} : Finset G) ∧ p.2 ∈ ({b} : Finset G) ∧ p.1 * p.2 = a * b := by
  refine ⟨(a, b), ⟨by simp, by simp, rfl⟩, ?_⟩
  intro p hp
  exact Prod.ext (by simpa using hp.1) (by simpa using hp.2.1)

/--
Kourovka Notebook Problem 21.34. Does there exist a unique product group that is not locally
invariant orderable?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_34 :
    ∃ (G : Type) (_ : Group G),
      IsUniqueProductGroup G ∧ ¬ IsLocallyInvariantOrderable G := by
  sorry

end UniqueProductLocallyInvariantOrder
