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

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Group Number Function

This file defines `groupNumber n`, the number of non-isomorphic finite groups of order $n$.
This is the OEIS sequence [A000001](https://oeis.org/A000001), sometimes denoted $\mathrm{gnu}(n)$
(the "group number") in the literature.

The values `groupNumber 0`, …, `groupNumber 4` and `groupNumber p` for prime `p` are computed.
-/

namespace GroupNumberFunction

/--
Objects of the category $\mathrm{Grp}$ that have (extended) cardinality equal to $n$.
We use `ENat.card` because the more usual `Nat.card` is defined to be $0$ for infinite
arguments, so it would yield the wrong count for order $0$.
-/
abbrev GrpOfOrder (n : ℕ) := {G : GrpCat.{0} // ENat.card G = n}

/--
Two groups are related if they are isomorphic in the category $\mathrm{Grp}$.
-/
def FiniteGrpSetoid (n : ℕ) : Setoid (GrpOfOrder n) where
  r := fun ⟨g1, _⟩ ⟨g2, _⟩ => Nonempty (g1 ≅ g2)
  iseqv := {
    refl := fun ⟨X, _⟩  => ⟨CategoryTheory.Iso.refl X⟩
    symm := fun ⟨a⟩ => ⟨a.symm⟩
    trans := fun ⟨a⟩ ⟨b⟩ => ⟨a.trans b⟩
  }

/--
Isomorphism classes of groups of order $n$.
-/
def NonIsoFiniteGrp (n : ℕ) := Quotient (FiniteGrpSetoid n)

/--
The number of non-isomorphic finite groups of order $n$, denoted $\mathrm{gnu}(n)$ in
the literature.

Equivalently this is the OEIS sequence [A000001](https://oeis.org/A000001), with
`groupNumber 0 = 0`, `groupNumber 1 = groupNumber 2 = groupNumber 3 = 1`,
`groupNumber 4 = 2`, etc.
-/
noncomputable def groupNumber (n : ℕ) : ℕ := Nat.card (NonIsoFiniteGrp n)

variable {n : ℕ}

theorem GrpOfOrder.natCard_eq (G : GrpOfOrder n) : Nat.card G.1 = n :=
  congrArg ENat.toNat G.2

/-- A group `G` with `n ≠ 0` elements, as a term of `GrpOfOrder n`. -/
abbrev GrpOfOrder.of (G : Type) [Group G] (hn : n ≠ 0) (hG : Nat.card G = n) : GrpOfOrder n :=
  ⟨GrpCat.of G, by
    have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ hn)
    have := Fintype.ofFinite G
    rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, hG]⟩

/-- Two groups of order `n` give the same isomorphism class if and only if they are isomorphic. -/
theorem NonIsoFiniteGrp.mk_eq_mk_iff {G H : GrpOfOrder n} :
    (Quotient.mk (FiniteGrpSetoid n) G = Quotient.mk (FiniteGrpSetoid n) H) ↔
      Nonempty (G.1 ≃* H.1) :=
  ⟨fun h => Nonempty.map CategoryTheory.Iso.groupIsoToMulEquiv (Quotient.exact h),
    fun ⟨e⟩ => Quotient.sound ⟨e.toGrpIso⟩⟩

/-- If every group of order `n ≠ 0` is isomorphic to `G`, then `groupNumber n = 1`. -/
theorem groupNumber_eq_one (G : Type) [Group G] (hn : n ≠ 0) (hG : Nat.card G = n)
    (h : ∀ H : GrpOfOrder n, Nonempty (H.1 ≃* G)) : groupNumber n = 1 :=
  Nat.card_eq_one_iff_exists.2 ⟨Quotient.mk _ (.of G hn hG), fun q =>
    Quotient.inductionOn q fun H => NonIsoFiniteGrp.mk_eq_mk_iff.2 (h H)⟩

/-- There are no groups of order $0$. -/
@[simp]
theorem groupNumber_zero : groupNumber 0 = 0 := by
  have : IsEmpty (NonIsoFiniteGrp 0) :=
    ⟨fun q => Quotient.inductionOn q fun G => ENat.card_ne_zero (α := G.1) (by simpa using G.2)⟩
  exact Nat.card_of_isEmpty

/-- There is exactly one group of order $1$. -/
@[simp]
theorem groupNumber_one : groupNumber 1 = 1 :=
  groupNumber_eq_one Unit one_ne_zero (by simp) fun H =>
    have : Subsingleton H.1 := (Nat.card_eq_one_iff_unique.1 H.natCard_eq).1
    ⟨mulEquivOfCyclicCardEq (by simp)⟩

/-- For a prime $p$, there is exactly one group of order $p$, the cyclic group. -/
theorem groupNumber_of_prime {p : ℕ} (hp : p.Prime) : groupNumber p = 1 :=
  have : Fact p.Prime := ⟨hp⟩
  have hG : Nat.card (Multiplicative (ZMod p)) = p := Nat.card_zmod p
  groupNumber_eq_one (Multiplicative (ZMod p)) hp.ne_zero hG fun H =>
    ⟨mulEquivOfPrimeCardEq H.natCard_eq hG⟩

/-- A group of order $4$ is cyclic or a Klein four-group. -/
theorem isCyclic_or_isKleinFour_of_card_eq_four {G : Type*} [Group G] (h : Nat.card G = 4) :
    IsCyclic G ∨ IsKleinFour G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by simp [h])
  refine or_iff_not_imp_left.2 fun hG => ⟨h, ?_⟩
  have hdvd : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd.2 fun x => by
    obtain ⟨k, hk, hx⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).1 (h ▸ orderOf_dvd_natCard x)
    interval_cases k
    · simp [hx]
    · simp [hx]
    · exact absurd (isCyclic_of_orderOf_eq_card x (by simp [hx, h])) hG
  refine ((Nat.dvd_prime Nat.prime_two).1 hdvd).resolve_left fun h1 => ?_
  have : Subsingleton G := Monoid.exp_eq_one_iff.1 h1
  simp [Nat.card_unique] at h

/-- There are exactly two groups of order $4$, the cyclic group and the Klein four-group. -/
theorem groupNumber_four : groupNumber 4 = 2 := by
  have hC : Nat.card (Multiplicative (ZMod 4)) = 4 := Nat.card_zmod 4
  have hV : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := IsKleinFour.card_four
  refine (Nat.card_eq_two_iff' (Quotient.mk _ (.of _ four_ne_zero hC))).2
    ⟨Quotient.mk _ (.of _ four_ne_zero hV), fun h => ?_,
      fun q => Quotient.inductionOn q fun H hH => ?_⟩
  · obtain ⟨e⟩ := NonIsoFiniteGrp.mk_eq_mk_iff.1 h
    exact IsKleinFour.not_isCyclic (G := Multiplicative (ZMod 2 × ZMod 2))
      (e.isCyclic.2 inferInstance)
  · refine NonIsoFiniteGrp.mk_eq_mk_iff.2 ?_
    obtain hc | hk := isCyclic_or_isKleinFour_of_card_eq_four H.natCard_eq
    · exact absurd (NonIsoFiniteGrp.mk_eq_mk_iff.2
        ⟨mulEquivOfCyclicCardEq (H.natCard_eq.trans hC.symm)⟩) hH
    · exact IsKleinFour.nonempty_mulEquiv

end GroupNumberFunction
