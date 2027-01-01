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
# Modular isomorphism problem for odd primes

Let $p$ be a prime and let $G$ be a finite $p$-group. The modular isomorphism problem asks whether
the group algebra $\mathbb{F}_p[G]$ determines $G$ up to isomorphism: if $H$ is another finite
$p$-group and $\mathbb{F}_p[G] \cong \mathbb{F}_p[H]$ as $\mathbb{F}_p$-algebras, must $G \cong H$?

García-Lucas, Margolis and del Río disproved the problem for $p = 2$ by exhibiting non-isomorphic
groups of order $2^9 = 512$ with isomorphic modular group algebras. For every odd prime the problem
remains open. Tuzzolo proved the positive answer for odd primes when the groups have exponent $p$
and nilpotency class less than $p$.

*References:*
- [Bra63] R. Brauer, *Representations of finite groups*, Lectures on Modern Mathematics, Vol. I,
  Wiley, 1963, Problem 2*.
- [Pas65] D. S. Passman, *The group algebras of groups of order $p^4$ over a modular field*,
  Michigan Math. J. **12** (1965), 405–415.
- [Mar22] L. Margolis, *The modular isomorphism problem: a survey*, Jahresber. Dtsch. Math.-Ver.
  **124** (2022), 157–196.
- [GLMdR22] Á. García-Lucas, L. Margolis and Á. del Río, *Non-isomorphic $2$-groups with
  isomorphic modular group algebras*, J. Reine Angew. Math. **783** (2022), 269–274.
- [Tuz26] D. Tuzzolo, *Short Jennings series and the modular isomorphism problem*,
  arXiv:2610.40868, 2026.

*AMS classification:* 20C05, 16S34, 20D15.
-/

@[expose] public section

namespace ModularIsomorphismProblemOddPrime

/-- A group isomorphism induces an isomorphism of modular group algebras. -/
@[category test, AMS 20]
theorem monoidAlgebra_congr_of_mulEquiv {p : ℕ} {G H : Type} [Group G] [Group H]
    (e : G ≃* H) :
    Nonempty (MonoidAlgebra (ZMod p) G ≃ₐ[ZMod p] MonoidAlgebra (ZMod p) H) :=
  ⟨MonoidAlgebra.domCongr (ZMod p) (ZMod p) e⟩

/-- Isomorphic modular group algebras have the same dimension, hence the groups have the same
order. -/
@[category test, AMS 20]
theorem card_eq_of_monoidAlgebra_algEquiv {p : ℕ} [Fact p.Prime] {G H : Type} [Group G] [Group H]
    [Fintype G] [Fintype H]
    (e : MonoidAlgebra (ZMod p) G ≃ₐ[ZMod p] MonoidAlgebra (ZMod p) H) :
    Fintype.card G = Fintype.card H := by
  have hG : Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) G) = Fintype.card G :=
    Module.finrank_eq_card_basis (MonoidAlgebra.basis G (ZMod p))
  have hH : Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) H) = Fintype.card H :=
    Module.finrank_eq_card_basis (MonoidAlgebra.basis H (ZMod p))
  rw [← hG, ← hH]
  exact e.toLinearEquiv.finrank_eq

/-- The modular group algebra is commutative if and only if the group is commutative. -/
@[category test, AMS 20]
theorem monoidAlgebra_mul_comm_iff {p : ℕ} [Fact p.Prime] {G : Type} [Group G] :
    (∀ x y : MonoidAlgebra (ZMod p) G, x * y = y * x) ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · intro h a b
    have hsingle : MonoidAlgebra.single a (1 : ZMod p) * MonoidAlgebra.single b 1 =
        MonoidAlgebra.single b 1 * MonoidAlgebra.single a 1 := h _ _
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul] at hsingle
    exact (MonoidAlgebra.single_left_inj (one_ne_zero (α := ZMod p))).mp hsingle
  · intro h
    let : CommGroup G := { mul_comm := h }
    exact mul_comm

/-- An abelian group and a non-abelian group cannot have isomorphic modular group algebras. -/
@[category test, AMS 20]
theorem not_algEquiv_of_comm_of_not_comm {p : ℕ} [Fact p.Prime] {G H : Type} [Group G] [Group H]
    (hG : ∀ a b : G, a * b = b * a) (hH : ¬ ∀ a b : H, a * b = b * a) :
    ¬ Nonempty (MonoidAlgebra (ZMod p) G ≃ₐ[ZMod p] MonoidAlgebra (ZMod p) H) := by
  rintro ⟨e⟩
  have hGcomm : ∀ x y : MonoidAlgebra (ZMod p) G, x * y = y * x :=
    (monoidAlgebra_mul_comm_iff (p := p)).mpr hG
  have hHcomm : ∀ x y : MonoidAlgebra (ZMod p) H, x * y = y * x := by
    intro x y
    apply e.symm.injective
    simpa using hGcomm (e.symm x) (e.symm y)
  exact hH ((monoidAlgebra_mul_comm_iff (p := p)).mp hHcomm)

/-- Any two groups of prime order `p` are isomorphic, so the modular isomorphism problem holds
when both groups have order `p`. -/
@[category test, AMS 20]
theorem mulEquiv_of_card_prime {p : ℕ} [Fact p.Prime] {G H : Type} [Group G] [Group H]
    [Fintype G] [Fintype H] (hG : Fintype.card G = p) (hH : Fintype.card H = p) :
    Nonempty (G ≃* H) :=
  ⟨mulEquivOfPrimeCardEq (G := G) (G' := H)
    (by rw [Nat.card_eq_fintype_card, hG]) (by rw [Nat.card_eq_fintype_card, hH])⟩

/--
Does the modular group algebra determine a finite $p$-group of odd order? For an odd prime $p$ and
finite $p$-groups $G$ and $H$, does an isomorphism $\mathbb{F}_p[G] \cong \mathbb{F}_p[H]$ of
$\mathbb{F}_p$-algebras imply that $G$ and $H$ are isomorphic?
-/
@[category research open, question, AMS 20]
theorem modular_isomorphism_problem_odd_prime :
    ∀ (p : ℕ), p.Prime → p ≠ 2 →
      ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H],
        IsPGroup p G → IsPGroup p H →
          Nonempty (MonoidAlgebra (ZMod p) G ≃ₐ[ZMod p] MonoidAlgebra (ZMod p) H) →
            Nonempty (G ≃* H) := by
  sorry

end ModularIsomorphismProblemOddPrime
