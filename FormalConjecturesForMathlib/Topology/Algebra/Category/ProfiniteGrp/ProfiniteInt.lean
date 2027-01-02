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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Group

/-!
# Profinite integers $\widehat{\mathbb{Z}}$ and profinite exponentiation

This file defines the ring of profinite integers
$\widehat{\mathbb{Z}} = \varprojlim_{n \in \mathbb{N}^+} \mathbb{Z}/n\mathbb{Z}$ as a subring of
$\prod_{n \in \mathbb{N}^+} \mathbb{Z}/n\mathbb{Z}$, together with continuous exponentiation
$g \mapsto g^a$ of elements of a profinite group by $a \in \widehat{\mathbb{Z}}$.
-/

@[expose] public section

open CategoryTheory

namespace ProfiniteGrp

/-- The natural-number representative of `ZMod.castHom h (ZMod m) x` equals `x.val % m`. -/
theorem zmod_val_castHom {m n : ℕ+} (h : (m : ℕ) ∣ n) (x : ZMod n) :
    (ZMod.castHom h (ZMod m) x).val = x.val % m := by
  rw [ZMod.castHom_apply]
  nth_rw 1 [← ZMod.natCast_zmod_val x]
  rw [ZMod.cast_natCast h, ZMod.val_natCast]

/-- For positive $n$, `(-1 : ZMod n).val = n - 1`. -/
theorem zmod_val_neg_one (n : ℕ+) : (-1 : ZMod n).val = (n : ℕ) - 1 := by
  rcases n with ⟨n, hn⟩
  cases n with
  | zero => exact absurd rfl (Nat.ne_of_gt hn)
  | succ k => exact ZMod.val_neg_one k

/-- The subring of $\prod_{n \in \mathbb{N}^+} \mathbb{Z}/n\mathbb{Z}$ consisting of compatible
families under the canonical reduction maps $\mathbb{Z}/n\mathbb{Z} \to \mathbb{Z}/m\mathbb{Z}$
for $m \mid n$. -/
def profiniteIntSubring : Subring (∀ n : ℕ+, ZMod n) where
  carrier := {a | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (a n) = a m}
  mul_mem' ha hb m n h := by
    simp only [Pi.mul_apply, map_mul, ha m n h, hb m n h]
  one_mem' m n h := by
    simp only [Pi.one_apply, map_one]
  add_mem' ha hb m n h := by
    simp only [Pi.add_apply, map_add, ha m n h, hb m n h]
  zero_mem' m n h := by
    simp only [Pi.zero_apply, map_zero]
  neg_mem' ha m n h := by
    simp only [Pi.neg_apply, map_neg, ha m n h]

/-- The ring of profinite integers $\widehat{\mathbb{Z}} = \varprojlim_n \mathbb{Z}/n\mathbb{Z}$. -/
abbrev ProfiniteInt : Type := profiniteIntSubring

/-- Every unit $\lambda \in \widehat{\mathbb{Z}}^\times$ reduces to $1 \pmod 2$. -/
theorem profiniteInt_unit_mod_two (lam : ProfiniteIntˣ) :
    lam.val.val 2 = 1 := by
  have : Fact (1 < ((2 : ℕ+) : ℕ)) := ⟨by decide⟩
  have hmul : lam.val.val 2 * lam.inv.val 2 = 1 :=
    congrArg (fun x : ProfiniteInt => x.val 2) lam.val_inv
  have hlt : (lam.val.val 2).val < 2 := ZMod.val_lt _
  have hne : (lam.val.val 2).val ≠ 0 := by
    intro h0
    have hzero : lam.val.val 2 = 0 := by
      rw [← ZMod.natCast_zmod_val (lam.val.val 2), h0, Nat.cast_zero]
    rw [hzero, zero_mul] at hmul
    exact zero_ne_one hmul
  rw [← ZMod.natCast_zmod_val (lam.val.val 2), show (lam.val.val 2).val = 1 by omega, Nat.cast_one]

/-- For $\lambda \in \widehat{\mathbb{Z}}^\times$, the unique element
$m = (\lambda - 1)/2 \in \widehat{\mathbb{Z}}$ satisfying $2m + 1 = \lambda$. -/
def halfPred (lam : ProfiniteIntˣ) : ProfiniteInt :=
  ⟨fun n => (((lam.val.val (2 * n)).val) / 2 : ℕ), by
    intro m n h
    have h2 : ((2 * m : ℕ+) : ℕ) ∣ ((2 * n : ℕ+) : ℕ) := Nat.mul_dvd_mul_left 2 h
    have hcompat := lam.val.property (2 * m) (2 * n) h2
    have hodd : ∀ k : ℕ+, (lam.val.val (2 * k)).val % 2 = 1 := by
      intro k
      have : Fact (1 < ((2 : ℕ+) : ℕ)) := ⟨by decide⟩
      have hdvd2 : ((2 : ℕ+) : ℕ) ∣ ((2 * k : ℕ+) : ℕ) := ⟨k, by simp⟩
      have hc2 := lam.val.property 2 (2 * k) hdvd2
      rw [profiniteInt_unit_mod_two lam] at hc2
      have hval := congrArg ZMod.val hc2
      rw [zmod_val_castHom, ZMod.val_one] at hval
      exact hval
    have hodd_n := hodd n
    have hodd_m := hodd m
    have hval := congrArg ZMod.val hcompat
    rw [zmod_val_castHom] at hval
    have hval' : (lam.val.val (2 * n)).val % (2 * (m : ℕ)) = (lam.val.val (2 * m)).val := hval
    set qn : ℕ := (lam.val.val (2 * n)).val / 2
    set qm : ℕ := (lam.val.val (2 * m)).val / 2
    have hkn : (lam.val.val (2 * n)).val = 2 * qn + 1 := by omega
    have hkm : (lam.val.val (2 * m)).val = 2 * qm + 1 := by omega
    have hmod_step : ∀ q : ℕ, (2 * q + 1) % (2 * (m : ℕ)) = 2 * (q % (m : ℕ)) + 1 := by
      intro q
      have hlt : 2 * (q % (m : ℕ)) + 1 < 2 * (m : ℕ) := by
        have := Nat.mod_lt q m.pos
        omega
      have heq : 2 * q + 1 = 2 * (m : ℕ) * (q / (m : ℕ)) + (2 * (q % (m : ℕ)) + 1) := by
        rw [mul_assoc, ← add_assoc, ← mul_add, Nat.div_add_mod]
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hmod_eq : qn % (m : ℕ) = qm % (m : ℕ) := by
      have h1 : (lam.val.val (2 * n)).val % (2 * (m : ℕ)) =
          (lam.val.val (2 * m)).val % (2 * (m : ℕ)) := by
        have hltm : (lam.val.val (2 * m)).val < 2 * (m : ℕ) := ZMod.val_lt _
        rw [hval', Nat.mod_eq_of_lt hltm]
      rw [hkn, hkm, hmod_step qn, hmod_step qm] at h1
      omega
    rw [map_natCast, ZMod.natCast_eq_natCast_iff]
    exact hmod_eq⟩

/-- `halfPred lam` satisfies $2 \cdot \operatorname{halfPred}(\lambda) + 1 = \lambda$ in
$\widehat{\mathbb{Z}}$. -/
theorem two_mul_halfPred_add_one (lam : ProfiniteIntˣ) :
    2 * halfPred lam + 1 = lam.val := by
  ext n
  change (2 : ZMod n) * (((lam.val.val (2 * n)).val / 2 : ℕ) : ZMod n) + 1 = lam.val.val n
  have hodd : (lam.val.val (2 * n)).val % 2 = 1 := by
    have : Fact (1 < ((2 : ℕ+) : ℕ)) := ⟨by decide⟩
    have hdvd2 : ((2 : ℕ+) : ℕ) ∣ ((2 * n : ℕ+) : ℕ) := ⟨n, by simp⟩
    have hc2 := lam.val.property 2 (2 * n) hdvd2
    rw [profiniteInt_unit_mod_two lam] at hc2
    have hval := congrArg ZMod.val hc2
    rw [zmod_val_castHom, ZMod.val_one] at hval
    exact hval
  have hk : 2 * ((lam.val.val (2 * n)).val / 2) + 1 = (lam.val.val (2 * n)).val := by omega
  have hcast : ((2 * ((lam.val.val (2 * n)).val / 2) + 1 : ℕ) : ZMod n) =
      ((lam.val.val (2 * n)).val : ZMod n) := congrArg Nat.cast hk
  have hlhs : (2 : ZMod n) * (((lam.val.val (2 * n)).val / 2 : ℕ) : ZMod n) + 1 =
      ((lam.val.val (2 * n)).val : ZMod n) := by
    simpa [Nat.cast_add, Nat.cast_mul] using hcast
  rw [hlhs]
  have hdvd : (n : ℕ) ∣ ((2 * n : ℕ+) : ℕ) := ⟨2, by simp [mul_comm]⟩
  have hcompat := lam.val.property n (2 * n) hdvd
  rw [← hcompat]
  nth_rw 2 [← ZMod.natCast_zmod_val (lam.val.val (2 * n))]
  rw [map_natCast]

/-- `halfPred` at $1 \in \widehat{\mathbb{Z}}^\times$ equals $0$. -/
theorem halfPred_one : halfPred 1 = 0 := by
  ext n
  change (((1 : ZMod (2 * n)).val / 2 : ℕ) : ZMod n) = 0
  have hlt : 1 < ((2 * n : ℕ+) : ℕ) := by
    have hn := n.pos
    change 1 < 2 * (n : ℕ)
    omega
  have : NeZero ((2 * n : ℕ+) : ℕ) := ⟨(2 * n).ne_zero⟩
  have hval : (1 : ZMod (2 * n)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt hlt
  rw [hval]
  simp

/-- `halfPred` at $-1 \in \widehat{\mathbb{Z}}^\times$ equals $-1$. -/
theorem halfPred_neg_one : halfPred (-1) = -1 := by
  ext n
  change ((((-1 : ZMod (2 * n)).val / 2 : ℕ) : ZMod n)) = -1
  have hval : (-1 : ZMod (2 * n)).val = 2 * (n : ℕ) - 1 := zmod_val_neg_one (2 * n)
  rw [hval]
  have hdiv : (2 * (n : ℕ) - 1) / 2 = (n : ℕ) - 1 := by
    have hn := n.pos
    omega
  rw [hdiv]
  have hn : 1 ≤ (n : ℕ) := n.pos
  rw [Nat.cast_sub hn, ZMod.natCast_self, zero_sub, Nat.cast_one]

/-- The compatible family in $\varprojlim_H (P / H)$ defining $g^a$ for $g \in P$ and
$a \in \widehat{\mathbb{Z}}$. -/
noncomputable def zhatPowLimitElem {P : ProfiniteGrp.{0}} (g : P) (a : ProfiniteInt) :
    ProfiniteGrp.limit (ProfiniteGrp.diagram P) :=
  ⟨fun H =>
    let q : P ⧸ H.toSubgroup := QuotientGroup.mk g
    let d : ℕ+ := ⟨orderOf q, orderOf_pos q⟩
    q ^ (a.val d).val,
  by
    intro H₁ H₂ f
    change QuotientGroup.map H₁.toSubgroup H₂.toSubgroup (MonoidHom.id P) f.le
      ((QuotientGroup.mk g : P ⧸ H₁.toSubgroup) ^
        (a.val ⟨orderOf (QuotientGroup.mk g : P ⧸ H₁.toSubgroup),
          orderOf_pos _⟩).val) =
      (QuotientGroup.mk g : P ⧸ H₂.toSubgroup) ^
        (a.val ⟨orderOf (QuotientGroup.mk g : P ⧸ H₂.toSubgroup),
          orderOf_pos _⟩).val
    set φ : P ⧸ H₁.toSubgroup →* P ⧸ H₂.toSubgroup :=
      QuotientGroup.map H₁.toSubgroup H₂.toSubgroup (MonoidHom.id P) f.le
    set q₁ : P ⧸ H₁.toSubgroup := QuotientGroup.mk g
    set q₂ : P ⧸ H₂.toSubgroup := QuotientGroup.mk g
    have hφ : φ q₁ = q₂ := rfl
    rw [map_pow, hφ]
    set d₁ : ℕ+ := ⟨orderOf q₁, orderOf_pos q₁⟩
    set d₂ : ℕ+ := ⟨orderOf q₂, orderOf_pos q₂⟩
    have hdvd : (d₂ : ℕ) ∣ (d₁ : ℕ) := by
      simpa [d₁, d₂, hφ] using orderOf_map_dvd φ q₁
    have hcompat := a.property d₂ d₁ hdvd
    have hmod : (a.val d₁).val ≡ (a.val d₂).val [MOD orderOf q₂] := by
      have hval := congrArg ZMod.val hcompat
      rw [zmod_val_castHom] at hval
      change (a.val d₁).val % (d₂ : ℕ) = (a.val d₂).val % (d₂ : ℕ)
      rw [hval, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    exact pow_eq_pow_iff_modEq.mpr hmod⟩

/-- Continuous exponentiation $g \mapsto g^a$ of an element $g$ of a profinite group $P$ by a
profinite integer $a \in \widehat{\mathbb{Z}}$, defined on each finite quotient $P / H$ via
$q \mapsto q^{a \bmod \operatorname{ord}(q)}$. -/
noncomputable def zhatPow {P : ProfiniteGrp.{0}} (g : P) (a : ProfiniteInt) : P :=
  (ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor P).symm (zhatPowLimitElem g a)

/-- Quotient projection of `zhatPow g a` modulo any open normal subgroup $H$. -/
theorem mk_zhatPow {P : ProfiniteGrp.{0}} (g : P) (a : ProfiniteInt)
    (H : OpenNormalSubgroup P) :
    (QuotientGroup.mk (zhatPow g a) : P ⧸ H.toSubgroup) =
      (QuotientGroup.mk g : P ⧸ H.toSubgroup) ^
        (a.val ⟨orderOf (QuotientGroup.mk g : P ⧸ H.toSubgroup), orderOf_pos _⟩).val := by
  have h := (ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor P).apply_symm_apply
    (zhatPowLimitElem g a)
  exact congrArg (fun x => x.val H) h

/-- Two elements of a profinite group are equal if their images in all quotients by open normal
subgroups agree. -/
theorem profinite_eq_of_forall_mk_eq {P : ProfiniteGrp.{0}} {x y : P}
    (h : ∀ H : OpenNormalSubgroup P,
      (QuotientGroup.mk x : P ⧸ H.toSubgroup) = QuotientGroup.mk y) : x = y := by
  apply ProfiniteGrp.toLimit_injective P
  apply Subtype.ext
  funext H
  exact h H

/-- $g^0 = 1$ in any profinite group. -/
theorem zhatPow_zero {P : ProfiniteGrp.{0}} (g : P) : zhatPow g 0 = 1 := by
  apply profinite_eq_of_forall_mk_eq
  intro H
  rw [mk_zhatPow, QuotientGroup.mk_one]
  set q : P ⧸ H.toSubgroup := QuotientGroup.mk g
  change q ^ (0 : ZMod _).val = 1
  rw [ZMod.val_zero, pow_zero]

/-- $g^1 = g$ in any profinite group. -/
theorem zhatPow_one {P : ProfiniteGrp.{0}} (g : P) : zhatPow g 1 = g := by
  apply profinite_eq_of_forall_mk_eq
  intro H
  rw [mk_zhatPow]
  set q : P ⧸ H.toSubgroup := QuotientGroup.mk g
  set d : ℕ+ := ⟨orderOf q, orderOf_pos q⟩
  have hmod : (1 : ZMod d).val ≡ 1 [MOD orderOf q] := by
    change (1 : ZMod (orderOf q)).val % orderOf q = 1 % orderOf q
    rw [ZMod.val_one_eq_one_mod, Nat.mod_mod]
  simpa using (pow_eq_pow_iff_modEq.mpr hmod : q ^ (1 : ZMod d).val = q ^ 1)

/-- $g^{-1} = g^{-1}$ for profinite exponent $-1 \in \widehat{\mathbb{Z}}$. -/
theorem zhatPow_neg_one {P : ProfiniteGrp.{0}} (g : P) : zhatPow g (-1) = g⁻¹ := by
  apply profinite_eq_of_forall_mk_eq
  intro H
  rw [mk_zhatPow, QuotientGroup.mk_inv]
  set q : P ⧸ H.toSubgroup := QuotientGroup.mk g
  set d : ℕ+ := ⟨orderOf q, orderOf_pos q⟩
  have hval : (-1 : ZMod d).val = orderOf q - 1 := zmod_val_neg_one d
  change q ^ (-1 : ZMod d).val = q⁻¹
  rw [hval]
  have hpos : 1 ≤ orderOf q := orderOf_pos q
  apply mul_right_cancel (b := q)
  rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one, inv_mul_cancel]

/-- $g^{a + b} = g^a g^b$ in any profinite group. -/
theorem zhatPow_add {P : ProfiniteGrp.{0}} (g : P) (a b : ProfiniteInt) :
    zhatPow g (a + b) = zhatPow g a * zhatPow g b := by
  apply profinite_eq_of_forall_mk_eq
  intro H
  rw [QuotientGroup.mk_mul, mk_zhatPow, mk_zhatPow, mk_zhatPow, ← pow_add]
  set q : P ⧸ H.toSubgroup := QuotientGroup.mk g
  set d : ℕ+ := ⟨orderOf q, orderOf_pos q⟩
  apply pow_eq_pow_iff_modEq.mpr
  change (a.val d + b.val d).val % orderOf q = ((a.val d).val + (b.val d).val) % orderOf q
  rw [ZMod.val_add]
  exact Nat.mod_mod _ _

/-- $(g^a)^b = g^{ab}$ in any profinite group. -/
theorem zhatPow_mul {P : ProfiniteGrp.{0}} (g : P) (a b : ProfiniteInt) :
    zhatPow g (a * b) = zhatPow (zhatPow g a) b := by
  apply profinite_eq_of_forall_mk_eq
  intro H
  rw [mk_zhatPow, mk_zhatPow, mk_zhatPow, ← pow_mul]
  set q : P ⧸ H.toSubgroup := QuotientGroup.mk g
  set d : ℕ+ := ⟨orderOf q, orderOf_pos q⟩
  set q' : P ⧸ H.toSubgroup := q ^ (a.val d).val
  set d' : ℕ+ := ⟨orderOf q', orderOf_pos q'⟩
  have hdvd : (d' : ℕ) ∣ (d : ℕ) := by
    change orderOf (q ^ (a.val d).val) ∣ orderOf q
    rw [orderOf_pow]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hcompat := b.property d' d hdvd
  have hmodb : (b.val d).val ≡ (b.val d').val [MOD orderOf q'] := by
    have hval := congrArg ZMod.val hcompat
    rw [zmod_val_castHom] at hval
    change (b.val d).val % (d' : ℕ) = (b.val d').val % (d' : ℕ)
    rw [hval, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hstep1 : q' ^ (b.val d').val = q' ^ (b.val d).val :=
    (pow_eq_pow_iff_modEq.mpr hmodb).symm
  have hstep2 : q ^ ((a.val d).val * (b.val d').val) = q ^ ((a.val d).val * (b.val d).val) := by
    rw [pow_mul, pow_mul]
    exact hstep1
  rw [hstep2]
  apply pow_eq_pow_iff_modEq.mpr
  change (a.val d * b.val d).val % orderOf q = ((a.val d).val * (b.val d).val) % orderOf q
  rw [ZMod.val_mul]
  exact Nat.mod_mod _ _

/-- Preimage of an open normal subgroup along a morphism of profinite groups. -/
def comapOpenNormal {P Q : ProfiniteGrp.{0}} (φ : P ⟶ Q) (H : OpenNormalSubgroup Q) :
    OpenNormalSubgroup P where
  toSubgroup := H.toSubgroup.comap φ.hom.toMonoidHom
  isOpen' := H.isOpen'.preimage φ.hom.continuous_toFun
  isNormal' := Subgroup.Normal.comap H.isNormal' φ.hom.toMonoidHom

/-- Continuous homomorphisms of profinite groups commute with profinite exponentiation. -/
theorem map_zhatPow {P Q : ProfiniteGrp.{0}} (φ : P ⟶ Q) (g : P) (a : ProfiniteInt) :
    φ (zhatPow g a) = zhatPow (φ g) a := by
  apply profinite_eq_of_forall_mk_eq
  intro H
  rw [mk_zhatPow]
  let H' : OpenNormalSubgroup P := comapOpenNormal φ H
  let ψ : P ⧸ H'.toSubgroup →* Q ⧸ H.toSubgroup :=
    QuotientGroup.map H'.toSubgroup H.toSubgroup φ.hom.toMonoidHom (fun _ hx => hx)
  have hψ : ∀ x : P, ψ (QuotientGroup.mk x) = QuotientGroup.mk (φ x) := fun _ => rfl
  rw [← hψ (zhatPow g a), mk_zhatPow, map_pow, hψ g]
  set q₁ : P ⧸ H'.toSubgroup := QuotientGroup.mk g
  set q₂ : Q ⧸ H.toSubgroup := QuotientGroup.mk (φ g)
  set d₁ : ℕ+ := ⟨orderOf q₁, orderOf_pos q₁⟩
  set d₂ : ℕ+ := ⟨orderOf q₂, orderOf_pos q₂⟩
  have hdvd : (d₂ : ℕ) ∣ (d₁ : ℕ) := by
    simpa [d₁, d₂, q₁, q₂, hψ g] using orderOf_map_dvd ψ q₁
  have hcompat := a.property d₂ d₁ hdvd
  apply pow_eq_pow_iff_modEq.mpr
  have hval := congrArg ZMod.val hcompat
  rw [zmod_val_castHom] at hval
  change (a.val d₁).val % (d₂ : ℕ) = (a.val d₂).val % (d₂ : ℕ)
  rw [hval, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- $1^a = 1$ in any profinite group. -/
theorem zhatPow_one_base {P : ProfiniteGrp.{0}} (a : ProfiniteInt) : zhatPow (1 : P) a = 1 := by
  apply profinite_eq_of_forall_mk_eq
  intro H
  rw [mk_zhatPow, QuotientGroup.mk_one, one_pow]

/-- Profinite exponentiation of a product of commuting elements distributes. -/
theorem zhatPow_mul_of_commute {P : ProfiniteGrp.{0}} {g h : P} (hcomm : Commute g h)
    (a : ProfiniteInt) : zhatPow (g * h) a = zhatPow g a * zhatPow h a := by
  apply profinite_eq_of_forall_mk_eq
  intro H
  rw [QuotientGroup.mk_mul, mk_zhatPow, mk_zhatPow, mk_zhatPow]
  set qg : P ⧸ H.toSubgroup := QuotientGroup.mk g
  set qh : P ⧸ H.toSubgroup := QuotientGroup.mk h
  have hqc : Commute qg qh := by
    change QuotientGroup.mk (g * h) = QuotientGroup.mk (h * g)
    rw [hcomm.eq]
  set N : ℕ+ := ⟨Nat.card (P ⧸ H.toSubgroup), Nat.card_pos⟩
  have hpow : ∀ (x : P ⧸ H.toSubgroup),
      x ^ (a.val ⟨orderOf x, orderOf_pos x⟩).val = x ^ (a.val N).val := by
    intro x
    set dx : ℕ+ := ⟨orderOf x, orderOf_pos x⟩
    have hdvd : (dx : ℕ) ∣ (N : ℕ) := orderOf_dvd_natCard x
    have hcompat := a.property dx N hdvd
    apply pow_eq_pow_iff_modEq.mpr
    have hval := congrArg ZMod.val hcompat
    rw [zmod_val_castHom hdvd] at hval
    change (a.val dx).val % (dx : ℕ) = (a.val N).val % (dx : ℕ)
    rw [hval, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  rw [QuotientGroup.mk_mul, hpow (qg * qh), hpow qg, hpow qh, hqc.mul_pow]

/-- Continuous conjugation endomorphism $x \mapsto h^{-1} x h$ of a profinite group. -/
def conjProfiniteHom {P : ProfiniteGrp.{0}} (h : P) : P ⟶ P :=
  let f : P →ₜ* P :=
    { toFun := fun x : P => h⁻¹ * x * h
      map_one' := by simp
      map_mul' := fun x y => by group
      continuous_toFun := by fun_prop }
  ProfiniteGrp.ofHom f

/-- Profinite exponentiation commutes with conjugation. -/
theorem zhatPow_conj {P : ProfiniteGrp.{0}} (g h : P) (a : ProfiniteInt) :
    zhatPow (h⁻¹ * g * h) a = h⁻¹ * zhatPow g a * h :=
  (map_zhatPow (conjProfiniteHom h) g a).symm

end ProfiniteGrp
