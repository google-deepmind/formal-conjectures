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
# The 15:14:13 conjecture: prime last digits in three neighboring bases

For a positive integer $P$ put $n = \lfloor\sqrt P\rfloor$ and
$m_P = \lfloor P^{1/4}/3 + 1/2\rfloor$. For $a = 0, 1, 2$ the base is $b_a = n + 3 m_P + a$ and
the last digit of $P$ in this base is $d_a = P \bmod b_a$. A test with base below two is omitted.
Let
$$
  C_a(X) = \#\{p \le X : p \text{ prime},\ d_a(p) \text{ prime}\}.
$$
The conjecture predicts $C_a(X) \sim \frac{C v_a}{4} \frac{X}{(\log X)^2}$ with
$(v_0, v_1, v_2) = (15, 14, 13)$ and
$C = \prod_{\ell \ge 5 \text{ prime}} \left(1 + \frac{1}{\ell(\ell - 1)}\right)$.

The reference derives the prediction from the multivariable Bateman–Horn conjecture of Destagnol
and Sofos and reports counts for all primes below $10^{11}$.

*Reference:* D. P. Singh, *The 15:14:13 Conjecture: Prime Last Digits in Three Neighboring
Bases*, [Hexagon:2612.07640v1](https://hexagonmath.org/2612.07640v1)
-/

@[expose] public section

open Asymptotics Filter

open scoped Topology

namespace PrimeLastDigitsThreeBases

/-- The rounded fourth root $m_P = \lfloor P^{1/4}/3 + 1/2 \rfloor$, in the integer form
$\lfloor(\lfloor(16P)^{1/4}\rfloor + 3)/6\rfloor$ noted in Section 12 of the reference. -/
def offset (P : ℕ) : ℕ := ((16 * P).sqrt.sqrt + 3) / 6

/-- The base $b_a = \lfloor\sqrt P\rfloor + 3 m_P + a$. -/
def base (a P : ℕ) : ℕ := P.sqrt + 3 * offset P + a

/-- The last digit $d_a = P \bmod b_a$ of $P$ in base $b_a$. A test with $b_a < 2$ is never
counted, see `not_prime_lastDigit_of_base_lt_two`. -/
def lastDigit (a P : ℕ) : ℕ := P % base a P

/-- $C_a(X)$: the number of primes $p \le X$ whose last digit in base $b_a$ is prime. -/
def count (a X : ℕ) : ℕ := Nat.count (fun p => p.Prime ∧ (lastDigit a p).Prime) (X + 1)

/-- The constant $C = \prod_{\ell \ge 5} \left(1 + \frac{1}{\ell(\ell - 1)}\right)$, a product over
primes $\ell$. -/
noncomputable def C : ℝ :=
  ∏' ℓ : {ℓ : ℕ // ℓ.Prime ∧ 5 ≤ ℓ}, (1 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)))

/-- The integer formula `offset` agrees with $m_P = \lfloor P^{1/4}/3 + 1/2 \rfloor$. -/
@[category API, AMS 11]
theorem offset_eq_floor (P : ℕ) : offset P = ⌊(P : ℝ) ^ (1 / 4 : ℝ) / 3 + 1 / 2⌋₊ := by
  have key (y : ℝ) (hy : 0 ≤ y) : ⌊√y⌋₊ = ⌊y⌋₊.sqrt := by
    rw [Nat.floor_eq_iff y.sqrt_nonneg]
    refine ⟨Real.le_sqrt_of_sq_le ?_, (Real.sqrt_lt' (by positivity)).2 ?_⟩
    · exact le_trans (mod_cast Nat.sqrt_le' ⌊y⌋₊) (Nat.floor_le hy)
    · exact (Nat.lt_floor_add_one y).trans_le (mod_cast Nat.lt_succ_sqrt' ⌊y⌋₊)
  have h₁ : (P : ℝ) ^ (1 / 4 : ℝ) = √√(P : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul P.cast_nonneg]
    norm_num
  have h₂ : √√((16 * P : ℕ) : ℝ) = 2 * √√(P : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [show (P : ℝ) ^ (1 / 4 : ℝ) / 3 + 1 / 2 = (√√((16 * P : ℕ) : ℝ) + 3) / 6 by
    rw [h₁, h₂]; ring, Nat.floor_div_ofNat, Nat.floor_add_ofNat (Real.sqrt_nonneg _),
    key _ (Real.sqrt_nonneg _), Real.nat_floor_real_sqrt_eq_nat_sqrt]
  rfl

/-- If $P$ is prime and $b_a < 2$, then $d_a$ is not prime. So an omitted test is never counted. -/
@[category API, AMS 11]
theorem not_prime_lastDigit_of_base_lt_two {a P : ℕ} (hP : P.Prime) (h : base a P < 2) :
    ¬ (lastDigit a P).Prime := by
  have h₁ : 0 < P.sqrt := Nat.sqrt_pos.2 hP.pos
  have h₂ : base a P = 1 := by unfold base at *; omega
  rw [lastDigit, h₂, Nat.mod_one]
  exact Nat.not_prime_zero

/-- The prime $107$ has bases $13, 14, 15$ and last digits $3, 9, 2$. -/
@[category test, AMS 11]
theorem lastDigit_107 : lastDigit 0 107 = 3 ∧ lastDigit 1 107 = 9 ∧ lastDigit 2 107 = 2 := by
  norm_num [lastDigit, base, offset]

/-- The prime $113$ has bases $13, 14, 15$ and last digits $9, 1, 8$. -/
@[category test, AMS 11]
theorem lastDigit_113 : lastDigit 0 113 = 9 ∧ lastDigit 1 113 = 1 ∧ lastDigit 2 113 = 8 := by
  norm_num [lastDigit, base, offset]

/-- For the primes $2$ and $3$ the base $b_0$ is $1$, so the last digit is $0$. -/
@[category test, AMS 11]
theorem lastDigit_two_three :
    base 0 2 = 1 ∧ lastDigit 0 2 = 0 ∧ base 0 3 = 1 ∧ lastDigit 0 3 = 0 := by
  norm_num [lastDigit, base, offset]

/-- The counts up to $113$ are $C_0(113) = 18$, $C_1(113) = 15$ and $C_2(113) = 14$. -/
@[category test, AMS 11]
theorem count_113 : count 0 113 = 18 ∧ count 1 113 = 15 ∧ count 2 113 = 14 := by
  decide +kernel

/--
**The 15:14:13 conjecture** (Conjecture 1.1 of the reference). For each $a \in \{0, 1, 2\}$,
$$
  C_a(X) \sim \frac{C v_a}{4} \frac{X}{(\log X)^2} \quad (X \to \infty),
$$
where $(v_0, v_1, v_2) = (15, 14, 13)$.
-/
@[category research open, AMS 11]
theorem prime_last_digits_15_14_13 (a : Fin 3) :
    (fun X : ℕ => (count a X : ℝ)) ~[atTop]
      fun X => C * ![15, 14, 13] a / 4 * X / (Real.log X) ^ 2 := by
  sorry

/--
The ratio form of the 15:14:13 conjecture: the three shares
$C_a(X) / (C_0(X) + C_1(X) + C_2(X))$ tend to $(15/42, 14/42, 13/42)$. The reference states
this after Conjecture 1.1 and leaves it open (abstract and Section 11). It follows from
`prime_last_digits_15_14_13`.
-/
@[category research open, AMS 11]
theorem prime_last_digits_15_14_13.variants.ratio (a : Fin 3) :
    Tendsto (fun X : ℕ => (count a X : ℝ) / (count 0 X + count 1 X + count 2 X)) atTop
      (𝓝 (![15, 14, 13] a / 42)) := by
  sorry

/--
A lower bound of the conjectured order: for each $a$ there is $c > 0$ with
$C_a(X) \ge c X/(\log X)^2$ for all large $X$. The reference leaves this open in the remark
after Theorem 1.2. It follows from `prime_last_digits_15_14_13`.
-/
@[category research open, AMS 11]
theorem prime_last_digits_15_14_13.variants.lower_bound (a : Fin 3) :
    ∃ c > (0 : ℝ), ∀ᶠ X : ℕ in atTop, c * X / (Real.log X) ^ 2 ≤ count a X := by
  sorry

end PrimeLastDigitsThreeBases
