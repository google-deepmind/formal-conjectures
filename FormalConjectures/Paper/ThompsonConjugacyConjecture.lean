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
# Thompson's Conjecture on Conjugacy Class Squares

John G. Thompson conjectured (published in Arad and Herzog, 1985) that every finite nonabelian
simple group $G$ possesses a conjugacy class $C \subseteq G$ such that $C^2 = G$, meaning every
element of $G$ is a product of two elements of $C$.

Because $1 \in C^2$ forces $C = C^{-1}$, any such conjugacy class is real and every element of $G$
is a single commutator; thus Thompson's conjecture implies Ore's conjecture (proved by Liebeck,
O'Brien, Shalev, and Tiep in 2010). While Thompson's conjecture has been verified for alternating
groups, sporadic groups, and many families of finite simple groups of Lie type, the general case
for all finite simple groups of Lie type remains open.

*References:*
- Z. Arad and M. Herzog (eds.), *Products of Conjugacy Classes in Groups*, Lecture Notes in
  Mathematics **1112**, Springer, 1985.
- E. W. Ellers and N. Gordeev, *On the conjectures of J. Thompson and O. Ore*, Trans. Amer. Math.
  Soc. **350** (1998), no. 9, 3657–3671.
- M. Larsen and P. H. Tiep, *Character estimates for finite classical groups and the Asymptotic
  Thompson Conjecture*, [arXiv:2403.09047](https://arxiv.org/abs/2403.09047) (2024).
-/

@[expose] public section

namespace ThompsonConjugacyConjecture

/--
A group $G$ has a *Thompson conjugacy class* if there exists an element $c \in G$ whose conjugacy
class $C$ satisfies $C \cdot C = G$: every element $g \in G$ can be written as $g = a b$ with
$a$ and $b$ conjugate to $c$.
-/
def HasThompsonClass (G : Type*) [Group G] : Prop :=
  ∃ c : G, ∀ g : G, ∃ a b : G, IsConj c a ∧ IsConj c b ∧ a * b = g

/--
**Thompson's Conjecture**: Every finite nonabelian simple group $G$ possesses a conjugacy class
$C$ such that $C^2 = G$.
-/
@[category research open, AMS 20]
theorem thompson_conjugacy_conjecture :
    ∀ (G : Type) [Group G] [Finite G],
      IsSimpleGroup G → (∃ x y : G, x * y ≠ y * x) → HasThompsonClass G := by
  sorry

/--
In a nontrivial group, the representative of a Thompson conjugacy class cannot be the identity.
-/
@[category test, AMS 20]
theorem thompson_class_ne_one {G : Type*} [Group G] [Nontrivial G] {c : G}
    (hc : ∀ g : G, ∃ a b : G, IsConj c a ∧ IsConj c b ∧ a * b = g) : c ≠ 1 := by
  rintro rfl
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨a, b, ha, hb, hab⟩ := hc g
  rw [isConj_iff] at ha hb
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  simp at hu hv
  rw [← hu, ← hv, one_mul] at hab
  exact hg hab.symm

/--
Any Thompson conjugacy class is real: its representative $c$ is conjugate to $c^{-1}$.
-/
@[category API, AMS 20]
theorem thompson_class_isConj_inv {G : Type*} [Group G] {c : G}
    (hc : ∀ g : G, ∃ a b : G, IsConj c a ∧ IsConj c b ∧ a * b = g) : IsConj c c⁻¹ := by
  obtain ⟨a, b, ha, hb, hab⟩ := hc 1
  have hba : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
  rw [hba] at hb
  have hainv : IsConj a⁻¹ c⁻¹ := by
    rw [isConj_iff] at ha ⊢
    obtain ⟨u, hu⟩ := ha
    refine ⟨u⁻¹, ?_⟩
    rw [← hu]
    group
  exact hb.trans hainv

/--
Having a Thompson conjugacy class implies the Ore property: every element of $G$ is a single
commutator $x y x^{-1} y^{-1}$.
-/
@[category API, AMS 20]
theorem thompson_implies_ore {G : Type*} [Group G] (h : HasThompsonClass G) :
    ∀ g : G, ∃ x y : G, x * y * x⁻¹ * y⁻¹ = g := by
  obtain ⟨c, hc⟩ := h
  have hreal : IsConj c c⁻¹ := thompson_class_isConj_inv hc
  intro g
  obtain ⟨a, b, ha, hb, hab⟩ := hc g
  have ha_inv : IsConj a⁻¹ c⁻¹ := by
    rw [isConj_iff] at ha ⊢
    obtain ⟨u, hu⟩ := ha
    refine ⟨u⁻¹, ?_⟩
    rw [← hu]
    group
  have hconj : IsConj a⁻¹ b := (ha_inv.trans hreal.symm).trans hb
  rw [isConj_iff] at hconj
  obtain ⟨y, hy⟩ := hconj
  refine ⟨a, y, ?_⟩
  calc
    a * y * a⁻¹ * y⁻¹ = a * (y * a⁻¹ * y⁻¹) := by group
    _ = a * b := by rw [hy]
    _ = g := hab

/--
No nontrivial abelian group has a Thompson conjugacy class, showing that the nonabelian hypothesis
in Thompson's conjecture is necessary.
-/
@[category test, AMS 20]
theorem not_hasThompsonClass_of_commGroup {G : Type*} [CommGroup G] [Nontrivial G] :
    ¬ HasThompsonClass G := by
  rintro ⟨c, hc⟩
  obtain ⟨g, hg⟩ := exists_ne (c * c)
  obtain ⟨a, b, ha, hb, hab⟩ := hc g
  rw [isConj_iff] at ha hb
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have ha' : a = c := by
    rw [← hu, mul_comm (u * c), ← mul_assoc, inv_mul_cancel, one_mul]
  have hb' : b = c := by
    rw [← hv, mul_comm (v * c), ← mul_assoc, inv_mul_cancel, one_mul]
  rw [ha', hb'] at hab
  exact hg hab.symm

/--
Any trivial group vacuously has a Thompson conjugacy class.
-/
@[category test, AMS 20]
theorem hasThompsonClass_of_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    HasThompsonClass G :=
  ⟨1, fun g => ⟨1, 1, IsConj.refl 1, IsConj.refl 1, Subsingleton.elim _ g⟩⟩

end ThompsonConjugacyConjecture
