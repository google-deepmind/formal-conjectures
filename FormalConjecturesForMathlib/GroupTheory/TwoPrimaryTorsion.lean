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
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-Primary Torsion Hensel Exponent Tower and Klein-Four Involution Classification

This file generalizes the `8`-torsion odd-power involution theorem (`g ^ 8 = 1 -> Odd k ->
(g ^ k) ^ k = g`) to the complete `2`-primary torsion tower `g ^ (2 ^ m) = 1` in any monoid `G`
(without assuming commutativity or inverses), together with its `@[to_additive]` additive
scalar-multiplication counterparts:

1. **Hensel Squaring Tower** (`Nat.exists_two_pow_add_three_mul_add_one_of_odd`):
   For every odd natural number `k` and every `d : ℕ`, there exists `q : ℕ` such that
   `k ^ (2 ^ (d + 1)) = 2 ^ (d + 3) * q + 1`.
2. **Universal `2 ^ m`-Torsion Odd-Power Permutation** (`Monoid.torsionTwoPowOddPowPerm`):
   In any monoid `G`, for every `m : ℕ` and every odd `k : ℕ`, the power map `x ↦ x ^ k`
   restricts to a permutation (`Equiv.Perm`) of `{g : G // g ^ (2 ^ m) = 1}`, with iterated
   order dividing `2 ^ (m - 2)` for `m ≥ 3` (and order dividing `2`, i.e. an involution, for
   `m ≤ 3`).
3. **Exact Klein-Four Involution Classification Modulo `2 ^ (d + 3)`**
   (`Nat.two_pow_add_three_dvd_sq_sub_one_iff`):
   For all `d : ℕ` and `1 ≤ k < 2 ^ (d + 3)`,
   `2 ^ (d + 3) ∣ k ^ 2 - 1 ↔ k = 1 ∨ k = 2 ^ (d + 2) - 1 ∨ k = 2 ^ (d + 2) + 1 ∨ k = 2 ^ (d + 3) - 1`.
   In particular, `8 = 2 ^ 3` (`d = 0`) is the unique maximal power of `2` for which every odd
   residue acts universally as a square-root of `1`.
-/

namespace Nat

/-- Hensel squaring tower for odd natural numbers: for every odd `k` and `d : ℕ`,
`k ^ (2 ^ (d + 1)) = 2 ^ (d + 3) * q + 1` for some `q : ℕ`. -/
theorem exists_two_pow_add_three_mul_add_one_of_odd {k : ℕ} (hk : Odd k) (d : ℕ) :
    ∃ q : ℕ, k ^ (2 ^ (d + 1)) = 2 ^ (d + 3) * q + 1 := by
  induction d with
  | zero =>
    rcases hk with ⟨u, rfl⟩
    rcases Nat.even_mul_succ_self u with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc
      (2 * u + 1) ^ (2 ^ (0 + 1)) = (2 * u + 1) * (2 * u + 1) := by ring
      _ = 4 * (u * (u + 1)) + 1 := by ring
      _ = 4 * (q + q) + 1 := by rw [hq]
      _ = 2 ^ (0 + 3) * q + 1 := by ring
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨2 ^ (m + 2) * q ^ 2 + q, ?_⟩
    have hpow : k ^ (2 ^ (m + 1 + 1)) = (k ^ (2 ^ (m + 1))) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow, hq]
    ring

/-- Divisibility form of the Hensel squaring tower: `2 ^ (d + 3) ∣ k ^ (2 ^ (d + 1)) - 1`
for every odd `k : ℕ`. -/
theorem two_pow_add_three_dvd_odd_pow_two_pow_sub_one {k : ℕ} (hk : Odd k) (d : ℕ) :
    2 ^ (d + 3) ∣ k ^ (2 ^ (d + 1)) - 1 := by
  rcases exists_two_pow_add_three_mul_add_one_of_odd hk d with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  omega

/-- Exact Klein-four characterization of square roots of `1` modulo `2 ^ (d + 3)`:
for `1 ≤ k < 2 ^ (d + 3)`, `2 ^ (d + 3) ∣ k ^ 2 - 1` holds if and only if
`k ∈ {1, 2 ^ (d + 2) - 1, 2 ^ (d + 2) + 1, 2 ^ (d + 3) - 1}`. -/
theorem two_pow_add_three_dvd_sq_sub_one_iff {d k : ℕ} (hk0 : 1 ≤ k) (hk : k < 2 ^ (d + 3)) :
    2 ^ (d + 3) ∣ k ^ 2 - 1 ↔
      k = 1 ∨ k = 2 ^ (d + 2) - 1 ∨ k = 2 ^ (d + 2) + 1 ∨ k = 2 ^ (d + 3) - 1 := by
  constructor
  · intro hdvd
    have hk_odd : Odd k := by
      rcases Nat.even_or_odd k with ⟨u, rfl⟩ | hodd
      · exfalso
        rcases u with _ | u'
        · omega
        · rcases hdvd with ⟨q, hq⟩
          have hsq_even : (u' + 1 + (u' + 1)) ^ 2 = 4 * ((u' + 1) * (u' + 1)) := by ring
          have hpos_uu : 1 ≤ (u' + 1) * (u' + 1) := Nat.mul_pos (Nat.succ_pos u') (Nat.succ_pos u')
          have hrhs : 2 ^ (d + 3) * q = 8 * (2 ^ d * q) := by ring
          rw [hsq_even, hrhs] at hq
          omega
      · exact hodd
    rcases hk_odd with ⟨u, rfl⟩
    have hu_bound : u < 2 * 2 ^ (d + 1) := by
      have hpow : 2 ^ (d + 3) = 4 * 2 ^ (d + 1) := by ring
      omega
    have hdvd_prod : 2 ^ (d + 1) ∣ u * (u + 1) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hsq : (2 * u + 1) ^ 2 - 1 = 4 * (u * (u + 1)) := by
        have h1 : (2 * u + 1) ^ 2 = 4 * (u * (u + 1)) + 1 := by ring
        omega
      have hrhs : 2 ^ (d + 3) * q = 4 * (2 ^ (d + 1) * q) := by ring
      rw [hsq, hrhs] at hq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hq
    rcases Nat.even_or_odd u with heven | hodd_u
    · have hcop : Nat.Coprime (2 ^ (d + 1)) (u + 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        rcases heven with ⟨v, rfl⟩
        omega
      have hdvd_u : 2 ^ (d + 1) ∣ u := hcop.dvd_of_dvd_mul_right hdvd_prod
      rcases hdvd_u with ⟨c, rfl⟩
      have hc_lt : c < 2 := by
        have hlt : 2 ^ (d + 1) * c < 2 ^ (d + 1) * 2 := by
          rw [Nat.mul_comm 2] at hu_bound
          exact hu_bound
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hc_cases : c = 0 ∨ c = 1 := by omega
      rcases hc_cases with rfl | rfl
      · left; ring
      · right; right; left; ring
    · have hcop : Nat.Coprime (2 ^ (d + 1)) u := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        rcases hodd_u with ⟨v, rfl⟩
        omega
      have hdvd_u1 : 2 ^ (d + 1) ∣ u + 1 := hcop.dvd_of_dvd_mul_left hdvd_prod
      rcases hdvd_u1 with ⟨c, hc⟩
      have hc_pos : 1 ≤ c := by
        rcases c with _ | c'
        · exfalso; simp at hc
        · omega
      have hc_le : c ≤ 2 := by
        have hlt : 2 ^ (d + 1) * c < 2 ^ (d + 1) * 3 := by omega
        have hc3 : c < 3 := Nat.lt_of_mul_lt_mul_left hlt
        omega
      have hc_cases : c = 1 ∨ c = 2 := by omega
      rcases hc_cases with rfl | rfl
      · right; left
        have hpow : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
        omega
      · right; right; right
        have hpow : 2 ^ (d + 3) = 4 * 2 ^ (d + 1) := by ring
        omega
  · have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 ^ d = m + 1 := ⟨2 ^ d - 1, by omega⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · refine ⟨2 * m + 1, ?_⟩
      have hp4 : 2 ^ (d + 2) = 4 * (m + 1) := by rw [← hm]; ring
      have hp8 : 2 ^ (d + 3) = 8 * (m + 1) := by rw [← hm]; ring
      have hk_eq : 2 ^ (d + 2) - 1 = 4 * m + 3 := by omega
      rw [hk_eq, hp8]
      have hsq : (4 * m + 3) ^ 2 = (8 * (m + 1)) * (2 * m + 1) + 1 := by ring
      omega
    · refine ⟨2 * m + 3, ?_⟩
      have hp4 : 2 ^ (d + 2) = 4 * (m + 1) := by rw [← hm]; ring
      have hp8 : 2 ^ (d + 3) = 8 * (m + 1) := by rw [← hm]; ring
      rw [hp4, hp8]
      have hsq : (4 * (m + 1) + 1) ^ 2 = (8 * (m + 1)) * (2 * m + 3) + 1 := by ring
      omega
    · refine ⟨8 * m + 6, ?_⟩
      have hp8 : 2 ^ (d + 3) = 8 * (m + 1) := by rw [← hm]; ring
      have hk_eq : 2 ^ (d + 3) - 1 = 8 * m + 7 := by omega
      rw [hk_eq, hp8]
      have hsq : (8 * m + 7) ^ 2 = (8 * (m + 1)) * (8 * m + 6) + 1 := by ring
      omega

end Nat

namespace Monoid

section TwoPrimaryTorsion

variable {G : Type*} [Monoid G]

/-- Iterating the power endomorphism `x ↦ x ^ k` `n` times sends `g` to `g ^ (k ^ n)`. -/
@[to_additive AddMonoid.nsmul_iterate_eq_pow_nsmul
  /-- Iterating scalar multiplication `x ↦ k • x` `n` times sends `g` to `(k ^ n) • g`. -/]
theorem pow_iterate_eq_pow_pow (k n : ℕ) (g : G) :
    ((fun x : G => x ^ k)^[n]) g = g ^ (k ^ n) := by
  induction n generalizing g with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, ← pow_mul, pow_succ']

/-- Universal `2`-primary torsion exponent law: in any monoid `G`, if `g ^ (2 ^ (d + 3)) = 1`
and `Odd k`, then iterating `x ↦ x ^ k` `2 ^ (d + 1)` times fixes `g`. -/
@[to_additive AddMonoid.nsmul_odd_iterate_eq_self_of_two_pow_nsmul_eq_zero
  /-- In any additive monoid `A`, if `(2 ^ (d + 3)) • g = 0` and `Odd k`, then iterating
  `x ↦ k • x` `2 ^ (d + 1)` times fixes `g`. -/]
theorem pow_odd_iterate_eq_self_of_pow_two_pow_eq_one {d k : ℕ} {g : G}
    (hg : g ^ (2 ^ (d + 3)) = 1) (hk : Odd k) :
    ((fun x : G => x ^ k)^[2 ^ (d + 1)]) g = g := by
  rw [pow_iterate_eq_pow_pow]
  rcases Nat.exists_two_pow_add_three_mul_add_one_of_odd hk d with ⟨q, hq⟩
  rw [hq, pow_add, pow_mul, hg, one_pow, one_mul, pow_one]

/-- The `2 ^ m`-torsion property `g ^ (2 ^ m) = 1` is preserved under any natural power `k`. -/
@[to_additive AddMonoid.two_pow_nsmul_nsmul_eq_zero
  /-- The `2 ^ m`-torsion property `(2 ^ m) • g = 0` is preserved under any natural scalar multiple
  `k`. -/]
theorem pow_two_pow_pow_eq_one {m : ℕ} {g : G} (hg : g ^ (2 ^ m) = 1) (k : ℕ) :
    (g ^ k) ^ (2 ^ m) = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hg, one_pow]

/-- The `2 ^ m`-torsion property `g ^ (2 ^ m) = 1` is preserved under iterated `k`-th powers. -/
@[to_additive AddMonoid.two_pow_nsmul_iterate_nsmul_eq_zero
  /-- The `2 ^ m`-torsion property `(2 ^ m) • g = 0` is preserved under iterated `k`-scalar
  multiplication. -/]
theorem pow_two_pow_iterate_pow_eq_one {m : ℕ} {g : G} (hg : g ^ (2 ^ m) = 1) (k n : ℕ) :
    (((fun y : G => y ^ k)^[n]) g) ^ (2 ^ m) = 1 := by
  rw [pow_iterate_eq_pow_pow]
  exact pow_two_pow_pow_eq_one hg (k ^ n)

/-- Left-inverse law on `2 ^ m`-torsion elements for iterated odd powers. -/
@[to_additive AddMonoid.nsmul_odd_iterate_sub_one_nsmul_eq_self
  /-- Left-inverse law on `2 ^ m`-torsion elements for iterated odd scalar multiples. -/]
theorem pow_odd_iterate_sub_one_pow_eq_self {m k : ℕ} {g : G}
    (hg : g ^ (2 ^ m) = 1) (hk : Odd k) :
    ((fun y : G => y ^ k)^[2 ^ (m + 1) - 1]) (g ^ k) = g := by
  have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hstep : ((fun y : G => y ^ k)^[2 ^ (m + 1) - 1]) (g ^ k) =
      ((fun y : G => y ^ k)^[2 ^ (m + 1)]) g := by
    have heq : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hpos
    conv_rhs => rw [← heq, Function.iterate_succ_apply]
  rw [hstep]
  have hg_lift : g ^ (2 ^ (m + 3)) = 1 := by
    have hp : 2 ^ (m + 3) = 2 ^ m * 8 := by ring
    rw [hp, pow_mul, hg, one_pow]
  exact pow_odd_iterate_eq_self_of_pow_two_pow_eq_one hg_lift hk

/-- Right-inverse law on `2 ^ m`-torsion elements for iterated odd powers. -/
@[to_additive AddMonoid.nsmul_odd_iterate_sub_one_apply_nsmul_eq_self
  /-- Right-inverse law on `2 ^ m`-torsion elements for iterated odd scalar multiples. -/]
theorem pow_odd_iterate_sub_one_apply_pow_eq_self {m k : ℕ} {g : G}
    (hg : g ^ (2 ^ m) = 1) (hk : Odd k) :
    (((fun y : G => y ^ k)^[2 ^ (m + 1) - 1]) g) ^ k = g := by
  have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hstep : (((fun y : G => y ^ k)^[2 ^ (m + 1) - 1]) g) ^ k =
      ((fun y : G => y ^ k)^[2 ^ (m + 1)]) g := by
    have heq : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hpos
    conv_rhs => rw [← heq, Function.iterate_succ_apply']
  rw [hstep]
  have hg_lift : g ^ (2 ^ (m + 3)) = 1 := by
    have hp : 2 ^ (m + 3) = 2 ^ m * 8 := by ring
    rw [hp, pow_mul, hg, one_pow]
  exact pow_odd_iterate_eq_self_of_pow_two_pow_eq_one hg_lift hk

/-- In any monoid `G`, for every `m : ℕ` and every odd `k : ℕ`, the power map `x ↦ x ^ k`
restricts to a permutation (`Equiv.Perm`) of the `2 ^ m`-torsion locus `{g : G // g ^ (2 ^ m) = 1}`. -/
@[to_additive AddMonoid.torsionTwoPowOddNsmulPerm
  /-- In any additive monoid `A`, for every `m : ℕ` and every odd `k : ℕ`, scalar multiplication
  `x ↦ k • x` restricts to a permutation of `{g : A // (2 ^ m) • g = 0}`. -/]
def torsionTwoPowOddPowPerm (G : Type*) [Monoid G] (m : ℕ) {k : ℕ} (hk : Odd k) :
    Equiv.Perm {g : G // g ^ (2 ^ m) = 1} where
  toFun x := ⟨x.1 ^ k, pow_two_pow_pow_eq_one x.2 k⟩
  invFun x := ⟨((fun y : G => y ^ k)^[2 ^ (m + 1) - 1]) x.1,
    pow_two_pow_iterate_pow_eq_one x.2 k (2 ^ (m + 1) - 1)⟩
  left_inv x := Subtype.ext (pow_odd_iterate_sub_one_pow_eq_self x.2 hk)
  right_inv x := Subtype.ext (pow_odd_iterate_sub_one_apply_pow_eq_self x.2 hk)

end TwoPrimaryTorsion

end Monoid

end
