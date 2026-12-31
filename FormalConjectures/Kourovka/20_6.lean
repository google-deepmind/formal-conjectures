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
# Kimmerle's prime graph question

[The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 20.6.

Let $G$ be a finite group and let $V(\mathbb{Z} G)$ be the group of normalized units of the
integral group ring. The prime graph question asks whether $G$ and $V(\mathbb{Z} G)$ have the same
Gruenberg--Kegel graph: distinct primes $p$ and $q$ are adjacent when the group has an element of
order $pq$.

The inclusion of the prime graph of $G$ into the prime graph of $V(\mathbb{Z} G)$ is elementary.
The two graphs have the same vertices: by Cohn and Livingstone (1965), the order of a torsion
unit of $\mathbb{Z} G$ divides the exponent of $G$, so by Cauchy's theorem the primes occurring as
orders of torsion units are exactly those occurring as orders of elements of $G$. Thus only the
edges remain to be compared.
The reverse inclusion is open. The question is Kourovka Notebook Problem 20.6. It reduces to
almost simple groups. After the first Zassenhaus conjecture was disproved, it remains a central
question on torsion units of integral group rings.

*References:*
- [Kim06] W. Kimmerle, *On the prime graph of the unit group of integral group rings of finite
  groups*, Contemp. Math. **420** (2006), 215–228.
- [KM] [Kourovka Notebook, Problem 20.6](https://arxiv.org/abs/1401.0300).
- [KK17] W. Kimmerle and A. Konovalov, *On the Gruenberg--Kegel graph of integral group rings of
  finite groups*, Internat. J. Algebra Comput. **27** (2017), 619–631.
- [EM18] F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*,
  Adv. Math. **339** (2018), 599–641.

*AMS classification:* 16S34, 20C05.
-/

@[expose] public section

namespace Kourovka.«20.6»

/-- The augmentation homomorphism $\mathbb{Z} G \to \mathbb{Z}$, summing coefficients. -/
noncomputable def augmentation (G : Type*) [Group G] : MonoidAlgebra ℤ G →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)).toRingHom

/-- The group $V(\mathbb{Z} G)$ of units of augmentation $1$. -/
noncomputable def NormalizedUnits (G : Type*) [Group G] : Subgroup (MonoidAlgebra ℤ G)ˣ where
  carrier := {u | augmentation G (u : MonoidAlgebra ℤ G) = 1}
  mul_mem' := by
    intro a b ha hb
    change augmentation G ((a * b : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) = 1
    rw [Units.val_mul, map_mul, ha, hb, mul_one]
  one_mem' := by
    change augmentation G ((1 : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) = 1
    rw [Units.val_one, map_one]
  inv_mem' := by
    intro u hu
    have hmul :
        augmentation G (u : MonoidAlgebra ℤ G) *
          augmentation G ((u⁻¹ : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    change augmentation G (u : MonoidAlgebra ℤ G) = 1 at hu
    change augmentation G ((u⁻¹ : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) = 1
    simpa [hu] using hmul

/-- The Gruenberg--Kegel adjacency relation: distinct primes $p$ and $q$ are adjacent when some
element has order $pq$. -/
def primeGraphAdj (X : Type*) [Group X] (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ≠ q ∧ ∃ x : X, orderOf x = p * q

/-- The canonical embedding of $G$ into the normalized units. -/
noncomputable def trivialUnit (G : Type*) [Group G] : G →* NormalizedUnits G where
  toFun g :=
    ⟨{ val := MonoidAlgebra.single g 1
       inv := MonoidAlgebra.single g⁻¹ 1
       val_inv := by simp [MonoidAlgebra.one_def]
       inv_val := by simp [MonoidAlgebra.one_def] }, by
      change augmentation G (MonoidAlgebra.single g 1) = 1
      simp [augmentation]⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    simp [MonoidAlgebra.one_def]
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    simp

/-- The canonical embedding of $G$ into $V(\mathbb{Z} G)$ is injective. -/
@[category test, AMS 16 20]
theorem trivialUnit_injective (G : Type*) [Group G] :
    Function.Injective (trivialUnit G) := by
  intro g h hgh
  have hval :
      (MonoidAlgebra.single g (1 : ℤ)) = MonoidAlgebra.single h 1 :=
    congrArg (fun u : NormalizedUnits G => ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)) hgh
  exact MonoidAlgebra.single_left_injective (by decide : (1 : ℤ) ≠ 0) hval

/-- The canonical embedding preserves orders of elements. -/
@[category test, AMS 16 20]
theorem orderOf_trivialUnit (G : Type*) [Group G] (g : G) :
    orderOf (trivialUnit G g) = orderOf g :=
  orderOf_injective (trivialUnit G) (trivialUnit_injective G) g

/-- The prime graph of $G$ embeds into the prime graph of $V(\mathbb{Z} G)$. -/
@[category test, AMS 16 20]
theorem primeGraphAdj_of_group (G : Type*) [Group G] {p q : ℕ}
    (h : primeGraphAdj G p q) : primeGraphAdj (NormalizedUnits G) p q := by
  rcases h with ⟨hp, hq, hpq, g, hg⟩
  exact ⟨hp, hq, hpq, trivialUnit G g, by rw [orderOf_trivialUnit, hg]⟩

/-- Gruenberg--Kegel adjacency is symmetric. -/
@[category test, AMS 16 20]
theorem primeGraphAdj_symm (X : Type*) [Group X] (p q : ℕ) :
    primeGraphAdj X p q ↔ primeGraphAdj X q p := by
  constructor
  · rintro ⟨hp, hq, hpq, x, hx⟩
    exact ⟨hq, hp, hpq.symm, x, by rw [hx, mul_comm]⟩
  · rintro ⟨hq, hp, hqp, x, hx⟩
    exact ⟨hp, hq, hqp.symm, x, by rw [hx, mul_comm]⟩

@[category API, AMS 16 20]
lemma augmentation_punit (x : MonoidAlgebra ℤ PUnit) : augmentation PUnit x = x.coeff 1 := by
  have hx : x.coeff = Finsupp.single (1 : PUnit) (x.coeff 1) := by
    apply Finsupp.ext
    intro g
    have hg : g = 1 := Subsingleton.elim _ _
    subst hg
    simp
  rw [augmentation, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_apply, hx]
  simp

@[category API, AMS 16 20]
lemma normalizedUnits_punit_eq_one (u : NormalizedUnits PUnit) : u = 1 := by
  have hu : augmentation PUnit ((u : (MonoidAlgebra ℤ PUnit)ˣ) : MonoidAlgebra ℤ PUnit) = 1 :=
    u.property
  have hval :
      ((u : (MonoidAlgebra ℤ PUnit)ˣ) : MonoidAlgebra ℤ PUnit) =
        MonoidAlgebra.single (1 : PUnit) 1 := by
    have hcoeff :
        ((u : (MonoidAlgebra ℤ PUnit)ˣ) : MonoidAlgebra ℤ PUnit).coeff =
          Finsupp.single (1 : PUnit)
            (((u : (MonoidAlgebra ℤ PUnit)ˣ) : MonoidAlgebra ℤ PUnit).coeff 1) := by
      apply Finsupp.ext
      intro g
      have hg : g = 1 := Subsingleton.elim _ _
      subst hg
      simp
    rw [augmentation_punit] at hu
    apply MonoidAlgebra.coeff_inj.1
    rw [hcoeff, hu]
    simp
  apply Subtype.ext
  apply Units.ext
  simpa [MonoidAlgebra.one_def] using hval

/-- The prime graph question holds for the trivial group. -/
@[category test, AMS 16 20]
theorem kimmerle_prime_graph_trivial (p q : ℕ) :
    primeGraphAdj (NormalizedUnits PUnit) p q ↔ primeGraphAdj PUnit p q := by
  constructor
  · rintro ⟨hp, hq, hpq, u, hu⟩
    have : u = 1 := normalizedUnits_punit_eq_one u
    have hord : orderOf u = 1 := by simp [this]
    have hpq1 : p * q = 1 := by rw [← hu, hord]
    have : 2 ≤ p * q := le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul hp.two_le hq.two_le)
    omega
  · rintro ⟨hp, hq, hpq, g, hg⟩
    have : g = 1 := Subsingleton.elim _ _
    have hord : orderOf g = 1 := by simp [this]
    have hpq1 : p * q = 1 := by rw [← hg, hord]
    have : 2 ≤ p * q := le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul hp.two_le hq.two_le)
    omega

/--
Kimmerle's prime graph question. Does every finite group have the same Gruenberg--Kegel graph as
the group of normalized units of its integral group ring?
-/
@[category research open, question, AMS 16 20]
theorem kimmerle_prime_graph_question :
    ∀ (G : Type) [Group G] [Fintype G] (p q : ℕ),
      primeGraphAdj (NormalizedUnits G) p q ↔ primeGraphAdj G p q := by
  sorry

end Kourovka.«20.6»
