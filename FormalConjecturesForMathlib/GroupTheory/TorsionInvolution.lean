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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Odd-Power Involutions on 8-Torsion Elements

Every odd integer `k` satisfies `k ^ 2 ≡ 1 [MOD 8]` because `(2 * u + 1) ^ 2 = 4 * u * (u + 1) + 1`
and `u * (u + 1)` is even. Consequently, in any monoid `G` (without assuming commutativity or
inverses), raising to an odd power `x ↦ x ^ k` restricts to an involution (`(g ^ k) ^ k = g`) and
hence an involutive permutation (`Equiv.Perm {g : G // g ^ 8 = 1}`) on the `8`-torsion locus.

By `@[to_additive]`, all results transfer simultaneously to odd scalar multiplication `x ↦ k • x`
on the `8`-torsion locus `{x : A // 8 • x = 0}` of any additive monoid or elliptic/Edwards curve
group (where `8` is the curve cofactor in Ed25519).

We also show:
* `8 = 2 ^ 3` is the sharp maximal power of `2` with this universal odd-involution property
  (`(3 : ℕ) • ((3 : ℕ) • (1 : ZMod 16)) ≠ 1`);
* in any commutative group, coprime subgroup verification `(a * t) ^ L = 1` with `a ^ L = 1`,
  `t ^ m = 1`, and `Nat.Coprime L m` forces `t = 1`.
-/

namespace Monoid

/-- Every odd natural number `k` satisfies `k * k = 8 * m + 1` for some `m : ℕ`. -/
theorem exists_eight_mul_add_one_of_odd {k : ℕ} (hk : Odd k) : ∃ m : ℕ, k * k = 8 * m + 1 := by
  rcases hk with ⟨u, rfl⟩
  rcases Nat.even_mul_succ_self u with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  calc
    (2 * u + 1) * (2 * u + 1) = 4 * (u * (u + 1)) + 1 := by ring
    _ = 4 * (m + m) + 1 := by rw [hm]
    _ = 8 * m + 1 := by ring

/-- Every odd natural number `k` satisfies `8 ∣ k ^ 2 - 1`. -/
theorem eight_dvd_sq_sub_one_of_odd {k : ℕ} (hk : Odd k) : 8 ∣ k ^ 2 - 1 := by
  rcases exists_eight_mul_add_one_of_odd hk with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [sq, hm]
  omega

section MonoidTorsionEight

variable {G : Type*} [Monoid G]

/-- In any monoid, every odd power acts as an involution on `8`-torsion elements:
if `g ^ 8 = 1` and `Odd k`, then `(g ^ k) ^ k = g`. -/
@[to_additive AddMonoid.nsmul_nsmul_eq_self_of_eight_nsmul_eq_zero
  /-- In any additive monoid, every odd natural scalar multiple acts as an involution on
  `8`-torsion elements: if `8 • g = 0` and `Odd k`, then `k • (k • g) = g`. -/]
theorem pow_pow_eq_self_of_pow_eight_eq_one {g : G} (hg : g ^ 8 = 1) {k : ℕ} (hk : Odd k) :
    (g ^ k) ^ k = g := by
  rcases exists_eight_mul_add_one_of_odd hk with ⟨m, hm⟩
  rw [← pow_mul, hm, pow_add, pow_mul, hg, one_pow, one_mul, pow_one]

/-- More generally, if `g ^ d = 1` for any divisor `d ∣ 8` and `Odd k`, then `(g ^ k) ^ k = g`. -/
@[to_additive /-- If `d • g = 0` for any divisor `d ∣ 8` and `Odd k`, then `k • (k • g) = g`. -/]
theorem pow_pow_eq_self_of_pow_eq_one_of_dvd_eight {g : G} {d : ℕ} (hd : d ∣ 8) (hg : g ^ d = 1)
    {k : ℕ} (hk : Odd k) : (g ^ k) ^ k = g := by
  have hg8 : g ^ 8 = 1 := by
    rcases hd with ⟨q, hq⟩
    rw [hq, pow_mul, hg, one_pow]
  exact pow_pow_eq_self_of_pow_eight_eq_one hg8 hk

/-- On `8`-torsion elements of any monoid, an odd power equals `1` iff the element itself is `1`. -/
@[to_additive AddMonoid.nsmul_eq_zero_iff_of_eight_nsmul_eq_zero
  /-- On `8`-torsion elements of any additive monoid, an odd scalar multiple equals `0` iff the
  element itself is `0`. -/]
theorem pow_eq_one_iff_of_pow_eight_eq_one {g : G} (hg : g ^ 8 = 1) {k : ℕ} (hk : Odd k) :
    g ^ k = 1 ↔ g = 1 := by
  constructor
  · intro hgk
    calc
      g = (g ^ k) ^ k := (pow_pow_eq_self_of_pow_eight_eq_one hg hk).symm
      _ = 1 ^ k := by rw [hgk]
      _ = 1 := one_pow k
  · rintro rfl
    exact one_pow k

/-- The `8`-torsion property `g ^ 8 = 1` is preserved by raising to any natural power `k`.
(In a non-commutative monoid `(g ^ k) ^ 8 = (g ^ 8) ^ k` holds because powers of a single element
commute.) -/
@[to_additive AddMonoid.eight_nsmul_nsmul_eq_zero
  /-- The `8`-torsion property `8 • g = 0` is preserved by any natural scalar multiple `k`. -/]
theorem pow_eight_pow_eq_one {g : G} (hg : g ^ 8 = 1) (k : ℕ) : (g ^ k) ^ 8 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hg, one_pow]

/-- Odd-power self-inverse permutation (`Equiv.Perm`) of the `8`-torsion subtype
`{g : G // g ^ 8 = 1}` in any monoid `G`. -/
@[to_additive /-- Odd-scalar self-inverse permutation (`Equiv.Perm`) of the `8`-torsion subtype
  `{g : G // 8 • g = 0}` in any additive monoid `G`. -/]
def oddPowTorsionEightPerm (G : Type*) [Monoid G] {k : ℕ} (hk : Odd k) :
    Equiv.Perm {g : G // g ^ 8 = 1} where
  toFun x := ⟨x.1 ^ k, pow_eight_pow_eq_one x.2 k⟩
  invFun x := ⟨x.1 ^ k, pow_eight_pow_eq_one x.2 k⟩
  left_inv x := Subtype.ext (pow_pow_eq_self_of_pow_eight_eq_one x.2 hk)
  right_inv x := Subtype.ext (pow_pow_eq_self_of_pow_eight_eq_one x.2 hk)

@[to_additive]
theorem oddPowTorsionEightPerm_involutive (G : Type*) [Monoid G] {k : ℕ} (hk : Odd k) :
    Function.Involutive (oddPowTorsionEightPerm G hk) := fun x ↦
  Subtype.ext (pow_pow_eq_self_of_pow_eight_eq_one x.2 hk)

end MonoidTorsionEight

section GroupSignedOddInvolution

variable {G : Type*} [Group G]

/-- Every odd integer `k : ℤ` satisfies `k * k = 8 * m + 1` for some `m : ℤ`. -/
theorem exists_int_eight_mul_add_one_of_odd {k : ℤ} (hk : Odd k) : ∃ m : ℤ, k * k = 8 * m + 1 := by
  rcases hk with ⟨u, rfl⟩
  rcases Int.even_mul_succ_self u with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  calc
    (2 * u + 1) * (2 * u + 1) = 4 * (u * (u + 1)) + 1 := by ring
    _ = 4 * (m + m) + 1 := by rw [hm]
    _ = 8 * m + 1 := by ring

/-- In any group, raising an `8`-torsion element twice to any odd integer power `k : ℤ`
returns the original element: `(g ^ k) ^ k = g`. -/
@[to_additive AddGroup.zsmul_zsmul_eq_self_of_eight_nsmul_eq_zero
  /-- In any additive group, scaling an `8`-torsion element twice by any odd integer `k : ℤ`
  returns the original element: `k • (k • g) = g`. -/]
theorem zpow_zpow_eq_self_of_pow_eight_eq_one {g : G} (hg : g ^ 8 = 1) {k : ℤ} (hk : Odd k) :
    (g ^ k) ^ k = g := by
  rcases exists_int_eight_mul_add_one_of_odd hk with ⟨m, hm⟩
  have hgZ : g ^ (8 : ℤ) = 1 := by exact_mod_cast hg
  rw [← zpow_mul, hm, zpow_add, zpow_mul, hgZ, one_zpow, one_mul, zpow_one]

end GroupSignedOddInvolution

section CoprimeCosetTorsionElimination

/-- In any commutative group, if `a ^ L = 1`, `t ^ m = 1`, `Nat.Coprime L m`, and `(a * t) ^ L = 1`,
then the torsion perturbation `t` is trivial (`t = 1`). -/
@[to_additive AddCommGroup.eq_zero_of_add_nsmul_eq_zero_of_coprime
  /-- In any additive commutative group, if `L • a = 0`, `m • t = 0`, `Nat.Coprime L m`, and
  `L • (a + t) = 0`, then the torsion perturbation `t` is zero (`t = 0`). -/]
theorem eq_one_of_mul_pow_eq_one_of_coprime {G : Type*} [CommGroup G] {a t : G} {L m : ℕ}
    (ha : a ^ L = 1) (ht : t ^ m = 1) (hcop : Nat.Coprime L m) (hat : (a * t) ^ L = 1) :
    t = 1 := by
  have htL : t ^ L = 1 := by
    rw [mul_pow, ha, one_mul] at hat
    exact hat
  have hdvd1 : orderOf t ∣ L := orderOf_dvd_of_pow_eq_one htL
  have hdvd2 : orderOf t ∣ m := orderOf_dvd_of_pow_eq_one ht
  have hord1 : orderOf t = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd1 hdvd2
  exact orderOf_eq_one_iff.mp hord1

end CoprimeCosetTorsionElimination

/-- Sharpness of `8 = 2 ^ 3`: on `ZMod 16` (`16 • 1 = 0`), the odd scalar `k = 3` does not act as
an involution (`3 • (3 • (1 : ZMod 16)) ≠ 1`). -/
theorem not_odd_nsmul_involution_zmod_sixteen :
    (16 : ℕ) • (1 : ZMod 16) = 0 ∧ Odd (3 : ℕ) ∧ (3 : ℕ) • ((3 : ℕ) • (1 : ZMod 16)) ≠ 1 := by
  refine ⟨?_, ⟨1, rfl⟩, ?_⟩
  · rw [nsmul_one, ZMod.natCast_self]
  · intro h
    have hcast : (((9 : ℕ) : ZMod 16)) = ((1 : ℕ) : ZMod 16) := by
      calc
        (((9 : ℕ) : ZMod 16)) = ((3 * 3 : ℕ) : ZMod 16) := rfl
        _ = (3 : ℕ) • ((3 : ℕ) • (1 : ZMod 16)) := by rw [← mul_nsmul, nsmul_one]
        _ = 1 := h
        _ = ((1 : ℕ) : ZMod 16) := rfl
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    omega

end Monoid
