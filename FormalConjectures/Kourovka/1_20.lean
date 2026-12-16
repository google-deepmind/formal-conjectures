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
# Problem 1.20 (Definability of normal subgroups)

by Yu. L. Ershov

For which groups, and for which classes of groups, is the lattice of normal subgroups
first-order definable in the lattice of all subgroups?

Formulas use inclusion as the only nonlogical symbol. Meets and joins are greatest lower and
least upper bounds, so their graphs are definable from inclusion.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51)
- R. Schmidt, [*Subgroup Lattices of Groups*](https://doi.org/10.1515/9783110868647), 1994,
  §2.2, on groups with the subgroup lattice of an elementary abelian group.
-/

@[expose] public section

namespace Kourovka.«1.20»

open FirstOrder FirstOrder.Language

/-- A single order formula recognizes normality in the subgroup lattice of $G$. -/
def DefinesNormal (φ : Language.order.Formula (Fin 1)) (G : Type*) [Group G] : Prop :=
  letI := Language.orderStructure (Subgroup G)
  ∀ v : Fin 1 → Subgroup G, φ.Realize v ↔ (v 0).Normal

/-- The normal subgroups form a parameter-free definable subset of the subgroup lattice. -/
def IsNormalLatticeDefinable (G : Type*) [Group G] : Prop :=
  letI := Language.orderStructure (Subgroup G)
  (∅ : Set (Subgroup G)).Definable₁ Language.order {H : Subgroup G | H.Normal}

/-- One formula works for every group in the class $C$. -/
def IsUniformlyNormalLatticeDefinable (C : (G : Type) → [Group G] → Prop) : Prop :=
  ∃ φ : Language.order.Formula (Fin 1), ∀ (G : Type) [Group G], C G → DefinesNormal φ G

def kourovka_1_20.answer : (G : Type) → [Group G] → Prop := sorry

/-- For which groups is the set of normal subgroups parameter-free first-order
definable in the lattice of all subgroups? -/
@[category research open, question value, AMS 20]
theorem kourovka_1_20 : ∀ (G : Type) [Group G],
    IsNormalLatticeDefinable G ↔ kourovka_1_20.answer G := by
  sorry

def kourovka_1_20.variants.classes.answer : ((G : Type) → [Group G] → Prop) → Prop := sorry

/-- For which classes of groups does a single parameter-free first-order formula define the
normal subgroups in the lattice of all subgroups of every group in the class? -/
@[category research open, question value, AMS 20]
theorem kourovka_1_20.variants.classes : ∀ C : (G : Type) → [Group G] → Prop,
    IsUniformlyNormalLatticeDefinable C ↔ kourovka_1_20.variants.classes.answer C := by
  sorry

@[category API, AMS 20]
theorem definable_iff_exists_formula (G : Type*) [Group G] :
    IsNormalLatticeDefinable G ↔ ∃ φ, DefinesNormal φ G := by
  let := Language.orderStructure (Subgroup G)
  unfold IsNormalLatticeDefinable Set.Definable₁
  rw [Set.empty_definable_iff]
  exact exists_congr fun φ ↦ by
    rw [Set.ext_iff]
    exact forall_congr' fun v ↦ Iff.comm

/-- The two endpoints of a bounded order, expressed using only inclusion. -/
def endpointFormula : Language.order.Formula (Fin 1) :=
  (∀' (Term.var (Sum.inl 0)).le (&0)) ⊔ (∀' (&0).le (Term.var (Sum.inl 0)))

@[category API, AMS 20]
theorem definesNormal_of_dedekind (G : Type*) [Group G] (h : ∀ H : Subgroup G, H.Normal) :
    DefinesNormal ⊤ G := by
  let := Language.orderStructure (Subgroup G)
  intro v
  simpa using h (v 0)

@[category API, AMS 20]
theorem definesNormal_of_simple (G : Type*) [Group G] [IsSimpleGroup G] :
    DefinesNormal endpointFormula G := by
  let := Language.orderStructure (Subgroup G)
  let _ : Language.order.OrderedStructure (Subgroup G) := ⟨fun _ ↦ Iff.rfl⟩
  intro v
  rw [endpointFormula, Formula.realize_sup]
  change ((∀ H : Subgroup G, v 0 ≤ H) ∨ (∀ H : Subgroup G, H ≤ v 0)) ↔ _
  constructor
  · rintro (h | h)
    · rw [show v 0 = ⊥ from le_bot_iff.mp (h ⊥)]
      infer_instance
    · rw [show v 0 = ⊤ from top_le_iff.mp (h ⊤)]
      infer_instance
  · intro h
    rcases h.eq_bot_or_eq_top with h | h <;> simp [h]

/-- In a Dedekind group every subgroup satisfies the truth formula. -/
@[category textbook, AMS 20]
theorem kourovka_1_20.variants.dedekind (G : Type*) [Group G] (h : ∀ H : Subgroup G, H.Normal) :
    IsNormalLatticeDefinable G :=
  (definable_iff_exists_formula G).2 ⟨⊤, definesNormal_of_dedekind G h⟩

/-- In a simple group normality is equivalent to being an endpoint. -/
@[category textbook, AMS 20]
theorem kourovka_1_20.variants.simple (G : Type*) [Group G] [IsSimpleGroup G] :
    IsNormalLatticeDefinable G :=
  (definable_iff_exists_formula G).2 ⟨_, definesNormal_of_simple G⟩

/-- The truth formula defines normality uniformly on the class of Dedekind groups. -/
@[category textbook, AMS 20]
theorem kourovka_1_20.variants.uniform_dedekind :
    IsUniformlyNormalLatticeDefinable (fun G _ ↦ ∀ H : Subgroup G, H.Normal) :=
  ⟨⊤, fun G _ h ↦ definesNormal_of_dedekind G h⟩

/-- The endpoint formula defines normality uniformly on the class of simple groups. -/
@[category textbook, AMS 20]
theorem kourovka_1_20.variants.uniform_simple :
    IsUniformlyNormalLatticeDefinable (fun G _ ↦ IsSimpleGroup G) :=
  ⟨endpointFormula, fun G _ _ ↦ definesNormal_of_simple G⟩

/-- If the same formula defines normality in two groups, any order isomorphism between
their subgroup lattices preserves and reflects normality. -/
@[category API, AMS 20]
theorem normal_iff_of_definesNormal {G K : Type*} [Group G] [Group K]
    {φ : Language.order.Formula (Fin 1)} (hG : DefinesNormal φ G) (hK : DefinesNormal φ K)
    (e : Subgroup G ≃o Subgroup K) (H : Subgroup G) : (e H).Normal ↔ H.Normal := by
  let := Language.orderStructure (Subgroup G)
  let := Language.orderStructure (Subgroup K)
  let _ : Language.order.OrderedStructure (Subgroup G) := ⟨fun _ ↦ Iff.rfl⟩
  let _ : Language.order.OrderedStructure (Subgroup K) := ⟨fun _ ↦ Iff.rfl⟩
  let v : Fin 1 → Subgroup G := fun _ ↦ H
  exact (hK (e ∘ v)).symm.trans ((StrongHomClass.realize_formula e φ).trans (hG v))

/-- In a uniformly definable class, an order isomorphism between the subgroup lattices
of any two members preserves and reflects normality. -/
@[category API, AMS 20]
theorem normal_iff_of_uniformlyNormalLatticeDefinable {C : (G : Type) → [Group G] → Prop}
    (hC : IsUniformlyNormalLatticeDefinable C) {G K : Type} [Group G] [Group K]
    (hG : C G) (hK : C K) (e : Subgroup G ≃o Subgroup K) (H : Subgroup G) :
    (e H).Normal ↔ H.Normal := by
  obtain ⟨φ, hφ⟩ := hC
  exact normal_iff_of_definesNormal (hφ G hG) (hφ K hK) e H

@[category API, AMS 20]
theorem normal_iff_of_orderIso {G : Type*} [Group G] (h : IsNormalLatticeDefinable G)
    (e : Subgroup G ≃o Subgroup G) (H : Subgroup G) : (e H).Normal ↔ H.Normal := by
  obtain ⟨φ, hφ⟩ := (definable_iff_exists_formula G).1 h
  exact normal_iff_of_definesNormal hφ hφ e H

/-- In a bounded poset of height two any two interior elements can be exchanged. -/
private noncomputable def swapInterior {L : Type*} [PartialOrder L] [BoundedOrder L]
    (hle : ∀ x y : L, x ≤ y ↔ x = ⊥ ∨ y = ⊤ ∨ x = y)
    (a b : L) (ha₀ : a ≠ ⊥) (ha₁ : a ≠ ⊤) (hb₀ : b ≠ ⊥) (hb₁ : b ≠ ⊤) : L ≃o L := by
  classical
  let e := Equiv.swap a b
  have e₀ : e ⊥ = ⊥ := Equiv.swap_apply_of_ne_of_ne ha₀.symm hb₀.symm
  have e₁ : e ⊤ = ⊤ := Equiv.swap_apply_of_ne_of_ne ha₁.symm hb₁.symm
  refine ⟨e, fun {x y} ↦ ?_⟩
  calc
    e x ≤ e y ↔ e x = e ⊥ ∨ e y = e ⊤ ∨ e x = e y := by rw [e₀, e₁, hle]
    _ ↔ x = ⊥ ∨ y = ⊤ ∨ x = y := by simp only [e.apply_eq_iff_eq]
    _ ↔ x ≤ y := (hle x y).symm

@[category API, AMS 20]
private theorem le_iff_of_card_prime_mul {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hG : Nat.card G = p * q) (H K : Subgroup G) :
    H ≤ K ↔ H = ⊥ ∨ K = ⊤ ∨ H = K := by
  constructor
  · intro h
    by_cases hH : H = ⊥
    · exact Or.inl hH
    by_cases hK : K = ⊤
    · exact Or.inr (Or.inl hK)
    have d := K.card_subgroup_dvd_card
    rw [hG] at d
    obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul d
    have hprime : Nat.Prime (Nat.card K) := by
      rcases (Nat.dvd_prime hp).1 ha with ha | ha <;> rcases (Nat.dvd_prime hq).1 hb with hb | hb
      · have hKb : K = ⊥ := K.eq_bot_of_card_eq (by simpa only [ha, hb, mul_one] using hab)
        exact (hH (le_bot_iff.mp (hKb ▸ h))).elim
      · simpa only [hab, ha, hb, one_mul] using hq
      · simpa only [hab, ha, hb, mul_one] using hp
      · exact (hK (K.eq_top_of_card_eq (by rw [hab, ha, hb, hG]))).elim
    rcases (Nat.dvd_prime hprime).1 (Subgroup.card_dvd_of_le h) with h₁ | heq
    · exact (hH (H.eq_bot_of_card_eq h₁)).elim
    · exact Or.inr (Or.inr (Subgroup.eq_of_le_of_card_ge h heq.ge))
  · rintro (rfl | rfl | rfl) <;> simp

/-- For groups of order $pq$ with primes $p \le q$, normality is definable precisely when every
subgroup is normal. The proper nontrivial subgroups form an antichain, so a lattice automorphism
exchanges a normal subgroup of order $q$ with any other of them. -/
@[category textbook, AMS 20]
theorem kourovka_1_20.variants.prime_mul (G : Type*) [Group G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (hG : Nat.card G = p * q) :
    IsNormalLatticeDefinable G ↔ ∀ H : Subgroup G, H.Normal := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hG]
    exact Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  refine ⟨?_, kourovka_1_20.variants.dedekind G⟩
  intro hd H
  by_cases h₀ : H = ⊥
  · subst H; infer_instance
  by_cases h₁ : H = ⊤
  · subst H; infer_instance
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) q (n := 1)
    (by rw [pow_one, hG]; exact dvd_mul_left q p)
  rw [pow_one] at hK
  have hi : K.index = p := by
    apply Nat.eq_of_mul_eq_mul_right hq.pos
    simpa only [hK, hG] using K.index_mul_card
  have hmin : (p * q).minFac = p := by
    have hdvd := Nat.minFac_dvd (p * q)
    have hm := Nat.minFac_prime (n := p * q) (by simp [hp.ne_one, hq.ne_one])
    rcases hm.dvd_mul.mp hdvd with d | d
    · exact ((Nat.dvd_prime hp).1 d).resolve_left hm.ne_one
    · have eq := ((Nat.dvd_prime hq).1 d).resolve_left hm.ne_one
      exact le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)) (hpq.trans_eq eq.symm)
  have hn : K.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [hi, hG, hmin])
  have hK₀ : K ≠ ⊥ := fun h ↦ hq.ne_one (hK.symm.trans (K.eq_bot_iff_card.mp h))
  have hK₁ : K ≠ ⊤ := by
    intro eq
    exact hp.ne_one (hi.symm.trans (Subgroup.index_eq_one.mpr eq))
  let e := swapInterior (le_iff_of_card_prime_mul hp hq hG) K H hK₀ hK₁ h₀ h₁
  have he : e K = H := Equiv.swap_apply_left K H
  exact he ▸ (normal_iff_of_orderIso hd e K).2 hn

/-- In $S_3$ a point stabilizer is nonnormal, whereas the subgroup of order three
is normal. Both are atoms and coatoms, so a lattice automorphism exchanges them. -/
@[category test, AMS 20]
theorem kourovka_1_20.variants.symmetric_three :
    ¬ IsNormalLatticeDefinable (Equiv.Perm (Fin 3)) := by
  intro hd
  have hG : Nat.card (Equiv.Perm (Fin 3)) = 2 * 3 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  let H := MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
  have hn := (kourovka_1_20.variants.prime_mul _ Nat.prime_two Nat.prime_three
    (by decide) hG).1 hd H
  let s := Equiv.swap (1 : Fin 3) 2
  let t := Equiv.swap (0 : Fin 3) 1
  have hs : s ∈ H := by
    change Equiv.swap (1 : Fin 3) 2 0 = 0
    decide
  have hc := hn.conj_mem s hs t
  have hm : (t * s * t⁻¹) (0 : Fin 3) ≠ 0 := by
    dsimp only [t, s]
    decide
  exact hm hc

end Kourovka.«1.20»
