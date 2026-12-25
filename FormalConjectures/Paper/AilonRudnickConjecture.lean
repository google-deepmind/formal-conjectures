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
# The Ailon–Rudnick conjecture

*References:*
* N. Ailon and Z. Rudnick, *Torsion points on curves and common divisors of $a^k-1$ and
  $b^k-1$*, Acta Arith. **113** (2004), no. 1, 31–38.
* [arXiv:math/0202102](https://arxiv.org/abs/math/0202102)
* J. Silverman, *Common divisors of $a^n - 1$ and $b^n - 1$*, AMS-MAA Joint Mathematics
  Meetings, 2005, Abstract 1006-11-361.
  https://jointmathematicsmeetings.org/meetings/national/jmm-archive/2110_abstracts/1046-11-361.pdf

Ailon and Rudnick study $\gcd(a^k-1,b^k-1)$ for fixed integers $a,b$ as $k$ varies. They observe
that $\gcd(a-1,b-1)$ always divides $\gcd(a^k-1,b^k-1)$. In Conjecture A they state: if $a$ and
$b$ are multiplicatively independent nonzero integers with $\gcd(a-1,b-1)=1$, then
$\gcd(a^k-1,b^k-1)=1$ for infinitely many $k\ge 1$. The same authors prove a strong form of the
statement for multiplicatively independent polynomials.

The formulation below is the usual extension of Conjecture A to integers $a,b\ge 2$: the greatest
common divisor attains its minimal value $\gcd(a-1,b-1)$ for infinitely many exponents. The
special case $a=2$, $b=3$ is the infinitude of $\{n\ge 1:\gcd(2^n-1,3^n-1)=1\}$.
-/

@[expose] public section

namespace AilonRudnickConjecture

open Nat (MultiplicativelyIndependent)

/-- For bases $a,b\ge 2$, `Nat.MultiplicativelyIndependent` is equivalent to the condition that
no positive powers of $a$ and $b$ are equal. -/
@[category test, AMS 11]
theorem multiplicativelyIndependent_iff_forall_pow_ne {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    MultiplicativelyIndependent a b ↔ ∀ r s : ℕ, 0 < r → 0 < s → a ^ r ≠ b ^ s := by
  have ha1 : (1 : ℝ) < a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hla : 0 < Real.log a := Real.log_pos ha1
  have hlb : 0 < Real.log b := Real.log_pos hb1
  have ha0 : (0 : ℝ) < a := by positivity
  have hb0 : (0 : ℝ) < b := by positivity
  constructor
  · intro h r s hr hs heq
    apply h
    refine ⟨(s : ℚ) / r, ?_⟩
    have hlog : (r : ℝ) * Real.log a = s * Real.log b := by
      rw [← Real.log_pow, ← Real.log_pow, ← Nat.cast_pow, ← Nat.cast_pow, heq]
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    rw [eq_div_iff hlb.ne', div_mul_eq_mul_div, div_eq_iff hr']
    linarith
  · rintro h ⟨q, hq⟩
    have hqpos : 0 < (q : ℝ) := by
      rw [hq]; exact div_pos hla hlb
    have hq0 : 0 < q := by exact_mod_cast hqpos
    have hn : 0 < q.num := Rat.num_pos.2 hq0
    set r := q.num.toNat with hrdef
    have hnum : (r : ℤ) = q.num := Int.toNat_of_nonneg hn.le
    have hrpos : 0 < r := by omega
    have hqeq : (q : ℝ) = (r : ℝ) / q.den := by
      rw [Rat.cast_def, ← hnum]; push_cast; ring
    have h1 : Real.log a * q.den = r * Real.log b := by
      have h2 : Real.log a = q * Real.log b := by
        rw [hq]; field_simp
      have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      rw [h2, hqeq]; field_simp
    have hpow : (a : ℝ) ^ q.den = (b : ℝ) ^ r := by
      apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
      rw [Real.log_pow, Real.log_pow]
      linarith
    apply h q.den r q.den_pos hrpos
    have : ((a ^ q.den : ℕ) : ℝ) = ((b ^ r : ℕ) : ℝ) := by push_cast; exact hpow
    exact_mod_cast this

/-- For $a,b\ge 1$ and $n\ge 1$, one always has
$\gcd(a-1,b-1)\mid\gcd(a^n-1,b^n-1)$. -/
@[category test, AMS 11]
theorem gcd_sub_one_dvd_gcd_pow_sub_one {a b n : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hn : 1 ≤ n) :
    Nat.gcd (a - 1) (b - 1) ∣ Nat.gcd (a ^ n - 1) (b ^ n - 1) :=
  Nat.dvd_gcd
    ((Nat.gcd_dvd_left (a - 1) (b - 1)).trans (Nat.sub_one_dvd_pow_sub_one a n))
    ((Nat.gcd_dvd_right (a - 1) (b - 1)).trans (Nat.sub_one_dvd_pow_sub_one b n))

/-- For $n=1$, one has $\gcd(2^1-1,3^1-1)=1$. -/
@[category test, AMS 11]
theorem gcd_two_pow_three_pow_one : Nat.gcd (2 ^ 1 - 1) (3 ^ 1 - 1) = 1 := by
  decide

/-- For $n=2$, one has $\gcd(2^2-1,3^2-1)=\gcd(3,8)=1$. -/
@[category test, AMS 11]
theorem gcd_two_pow_three_pow_two : Nat.gcd (2 ^ 2 - 1) (3 ^ 2 - 1) = 1 := by
  decide

/-- For $n=3$, one has $\gcd(2^3-1,3^3-1)=1$. -/
@[category test, AMS 11]
theorem gcd_two_pow_three_pow_three : Nat.gcd (2 ^ 3 - 1) (3 ^ 3 - 1) = 1 := by
  decide

/-- For $n=5$, one has $\gcd(2^5-1,3^5-1)=1$. -/
@[category test, AMS 11]
theorem gcd_two_pow_three_pow_five : Nat.gcd (2 ^ 5 - 1) (3 ^ 5 - 1) = 1 := by
  decide

/-- For $n=6$, one has $\gcd(2^6-1,3^6-1)=\gcd(63,728)=7>1$. -/
@[category test, AMS 11]
theorem gcd_two_pow_three_pow_six : Nat.gcd (2 ^ 6 - 1) (3 ^ 6 - 1) = 7 := by
  decide

/-- The value at $n=6$ is strictly larger than $1$. -/
@[category test, AMS 11]
theorem one_lt_gcd_two_pow_three_pow_six : 1 < Nat.gcd (2 ^ 6 - 1) (3 ^ 6 - 1) := by
  decide

/-- For every positive $n$, one has $\gcd(2^n-1,4^n-1)=2^n-1$. -/
@[category test, AMS 11]
theorem gcd_two_pow_four_pow (n : ℕ) (_hn : 0 < n) :
    Nat.gcd (2 ^ n - 1) (4 ^ n - 1) = 2 ^ n - 1 := by
  have h4 : 4 ^ n = (2 ^ n) ^ 2 := by
    rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, mul_comm]
  have hfac : 4 ^ n - 1 = (2 ^ n - 1) * (2 ^ n + 1) := by
    rw [h4, ← one_pow 2, Nat.sq_sub_sq, mul_comm]
    simp
  rw [hfac]
  exact Nat.gcd_eq_left (dvd_mul_right _ _)

/-- The bases $2$ and $4$ are multiplicatively dependent, since $2^2=4^1$. -/
@[category test, AMS 11]
theorem not_multiplicativelyIndependent_two_four :
    ¬ MultiplicativelyIndependent 2 4 := by
  rw [multiplicativelyIndependent_iff_forall_pow_ne (by decide) (by decide)]
  intro h
  exact h 2 1 (by decide) (by decide) (by decide)

/-- The equality $\gcd(2^n-1,4^n-1)=\gcd(2-1,4-1)$ holds only for $n=1$. -/
@[category test, AMS 11]
theorem two_four_minimal_gcd_iff (n : ℕ) (hn : 0 < n) :
    Nat.gcd (2 ^ n - 1) (4 ^ n - 1) = Nat.gcd (2 - 1) (4 - 1) ↔ n = 1 := by
  have hgcd : Nat.gcd (2 - 1) (4 - 1) = 1 := by decide
  rw [gcd_two_pow_four_pow n hn, hgcd]
  constructor
  · intro h
    have hpow : 2 ^ n = 2 := by
      have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      omega
    exact Nat.pow_right_injective (by decide : 1 < 2) (hpow.trans (pow_one 2).symm)
  · rintro rfl
    decide

/-- The set of positive $n$ with $\gcd(2^n-1,4^n-1)=\gcd(1,3)$ is the singleton $\{1\}$. -/
@[category test, AMS 11]
theorem two_four_minimal_gcd_set :
    {n : ℕ | 0 < n ∧ Nat.gcd (2 ^ n - 1) (4 ^ n - 1) = Nat.gcd (2 - 1) (4 - 1)} = {1} := by
  ext n
  constructor
  · intro hn
    exact (two_four_minimal_gcd_iff n hn.1).mp hn.2
  · intro hn
    subst hn
    exact ⟨by decide, by decide⟩

/-- The bases $2$ and $3$ are multiplicatively independent. -/
@[category test, AMS 11]
theorem multiplicativelyIndependent_two_three : MultiplicativelyIndependent 2 3 := by
  rw [multiplicativelyIndependent_iff_forall_pow_ne (by decide) (by decide)]
  intro r s hr _hs heq
  have hEven : Even (2 ^ r) := (Nat.even_pow).2 ⟨even_two, hr.ne'⟩
  have hOdd : Odd (3 ^ s) := Odd.pow (by decide : Odd 3)
  rw [heq] at hEven
  exact (Nat.not_even_iff_odd.2 hOdd) hEven

/-- **Ailon–Rudnick conjecture.** If $a,b\ge 2$ are multiplicatively independent, then
$\gcd(a^n-1,b^n-1)=\gcd(a-1,b-1)$ for infinitely many positive integers $n$. -/
@[category research open, AMS 11]
theorem ailon_rudnick_conjecture (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hind : MultiplicativelyIndependent a b) :
    Set.Infinite {n : ℕ | 0 < n ∧ Nat.gcd (a ^ n - 1) (b ^ n - 1) = Nat.gcd (a - 1) (b - 1)} := by
  sorry

/-- The Ailon–Rudnick conjecture implies that $\gcd(2^n-1,3^n-1)=1$ for infinitely many
positive integers $n$. -/
@[category test, AMS 11]
theorem two_three_of_ailon_rudnick
    (h : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → MultiplicativelyIndependent a b →
      Set.Infinite {n : ℕ | 0 < n ∧ Nat.gcd (a ^ n - 1) (b ^ n - 1) = Nat.gcd (a - 1) (b - 1)}) :
    Set.Infinite {n : ℕ | 0 < n ∧ Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1} := by
  have hgcd : Nat.gcd (2 - 1) (3 - 1) = 1 := by decide
  simpa [hgcd] using h 2 3 (by decide) (by decide) multiplicativelyIndependent_two_three

/-- **Ailon–Rudnick conjecture, special case $(a,b)=(2,3)$.** There are infinitely many
positive integers $n$ such that $\gcd(2^n-1,3^n-1)=1$. -/
@[category research open, AMS 11]
theorem ailon_rudnick_conjecture.variants.two_three :
    Set.Infinite {n : ℕ | 0 < n ∧ Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1} := by
  sorry

end AilonRudnickConjecture
