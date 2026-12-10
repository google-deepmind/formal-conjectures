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
# Cooper's level 11 Apéry-like sequence and its congruences

*Reference:* [arxiv/2302.00757](https://arxiv.org/abs/2302.00757)
**Apéry-like sequences defined by four-term recurrence relations**
by *Shaun Cooper*

## The sequence

The paper studies sequences `T` defined by a four-term recurrence relation. The level
`11` sequence `T₁₁` is defined by

$$(n+1)^3 T(n+1) = 2(2n+1)(5n^2+5n+2)\,T(n) - 8n(7n^2+1)\,T(n-1)
  + 22n(2n-1)(n-1)\,T(n-2)$$

together with the single initial condition `T(0) = 1`. This is the recurrence in the
abstract and in Section 5 ("The level 11 theory"); it is the case
`(a, b, c, d, e) = (10, 4, -56, -8, 22)` of Table 5 of the paper. The coefficients of
`T(n-1)` and `T(n-2)` vanish at `n = 0` and `n = 1`, so the initial condition `T(0) = 1`
starts the recurrence. The first terms are
`1, 4, 28, 268, 3004, 36784, 476476, 6418192, 88986172, 1261473136, 18200713168`.

## The conjectures

* `cooper_lucas_digits` is Conjecture 5.1: `T(n) ≡ T(n_0)T(n_1)⋯T(n_r) (mod p)`, where
  `n = n_0 + n_1 p + ⋯ + n_r p^r` is the base-`p` expansion of `n`, for every prime `p`.
* `cooper_lucas` is the single-step form `T(pn) ≡ T(n) (mod p)` of Conjecture 5.1.
* `cooper_supercongruence` is the first part of Conjecture 11.1: `T(pn) ≡ T(n) (mod p^2)`
  for `p ∈ {2, 59, 5581}`.
* `cooper_supercongruence_two` is the second part of Conjecture 11.1: the refinement
  `T(2n) ≡ T(n) (mod 2^6)` with three exceptional families of `n`.

## Note on the definition

The recurrence divides by `(n+1)^3`. The paper deduces integrality of `T(n)` from the
`q`-expansions of the modular forms `X` and `Z`, not from the recurrence, so `T` is
defined here using integer division. The division is exact: `T_succ_mul` records the
recurrence with the division cleared, and it is the statement that the values of `T` are
the integers of the paper. Its proof is the integrality result, which is not formalised
here.
-/

@[expose] public section

namespace Arxiv.«2302.00757»

/-- Numerator of the four-term recurrence at index `n`, where `x = T n`, `y = T (n-1)` and
`z = T (n-2)`. The coefficients are those of the level 11 recurrence of the paper. -/
def recurrenceNumerator (n : ℕ) (x y z : ℤ) : ℤ :=
  2 * (2 * (n : ℤ) + 1) * (5 * (n : ℤ) ^ 2 + 5 * (n : ℤ) + 2) * x
    - 8 * (n : ℤ) * (7 * (n : ℤ) ^ 2 + 1) * y
    + 22 * (n : ℤ) * (2 * (n : ℤ) - 1) * ((n : ℤ) - 1) * z

/-- The level 11 sequence `T₁₁` of the paper: the integer sequence defined by the
four-term recurrence and `T 0 = 1`. -/
def T : ℕ → ℤ
  | 0 => 1
  | n + 1 => recurrenceNumerator n (T n) (T (n - 1)) (T (n - 2)) / ((n : ℤ) + 1) ^ 3
termination_by n => n
decreasing_by
  simp_wf
  all_goals exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- The four-term recurrence with the division cleared: `(n+1)^3` divides the numerator.
This is the integrality of `T`, which the paper deduces from the modular forms `X` and `Z`.
-/
@[category API, AMS 5 11]
theorem T_succ_mul (n : ℕ) :
    ((n : ℤ) + 1) ^ 3 * T (n + 1) =
      recurrenceNumerator n (T n) (T (n - 1)) (T (n - 2)) := by
  sorry

/-- The first eleven values of `T`, as listed in the paper. -/
@[category test, AMS 5 11]
theorem T_values :
    (T 0, T 1, T 2, T 3, T 4, T 5, T 6, T 7, T 8, T 9, T 10) =
      (1, 4, 28, 268, 3004, 36784, 476476, 6418192, 88986172, 1261473136,
        18200713168) := by
  norm_num [T, recurrenceNumerator]

/-- **Conjecture 5.1.** For every prime `p` and every `n`,
`T(n) ≡ T(n_0)T(n_1)⋯T(n_r) (mod p)`, where `n = n_0 + n_1 p + ⋯ + n_r p^r` is the
base-`p` expansion of `n`; `Nat.digits` lists the digits with the least significant first.
-/
@[category research open, AMS 5 11]
theorem cooper_lucas_digits (p : ℕ) (hp : p.Prime) (n : ℕ) :
    T n ≡ ((Nat.digits p n).map T).prod [ZMOD p] := by
  sorry

/-- **Conjecture 5.1, single-step form.** For every prime `p` and every `n`,
`T(pn) ≡ T(n) (mod p)`. This is the case where the base-`p` expansion ends in a zero digit.

This is *proved* here from `cooper_lucas_digits` (the digit-product form, which is the open
conjecture), so it is tagged `API` rather than `research open`. -/
@[category API, AMS 5 11]
theorem cooper_lucas (p : ℕ) (hp : p.Prime) (n : ℕ) :
    T (p * n) ≡ T n [ZMOD p] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hp' : 1 < p := hp.one_lt
  have hzero : T 0 = 1 := by rw [T]
  have h1 := cooper_lucas_digits p hp (p * n)
  have h2 := cooper_lucas_digits p hp n
  rw [Nat.digits_base_mul hp' hn, List.map_cons, List.prod_cons, hzero, one_mul] at h1
  exact h1.trans h2.symm

/-- **Conjecture 11.1, first part.** If `p ∈ {2, 59, 5581}`, then
`T(pn) ≡ T(n) (mod p^2)` for every `n`. The paper tests all primes `p < 10000` and finds
no other primes with this property. -/
@[category research open, AMS 5 11]
theorem cooper_supercongruence (p : ℕ) (hp : p ∈ ({2, 59, 5581} : Finset ℕ)) (n : ℕ) :
    T (p * n) ≡ T n [ZMOD (p : ℤ) ^ 2] := by
  sorry

/-- **Conjecture 11.1, second part.** For `n ≥ 1`, `T(2n) ≡ T(n) (mod 2^6)` unless `n = 1`,
or `n = 1 + 2^(j-1)` for some `j ≥ 1`, or `n = 1 + 3 ⋅ 2^j` for some `j ≥ 1`. -/
@[category research open, AMS 5 11]
theorem cooper_supercongruence_two (n : ℕ) (hn : 1 ≤ n) (h_one : n ≠ 1)
    (h_two : ∀ j : ℕ, 1 ≤ j → n ≠ 1 + 2 ^ (j - 1))
    (h_three : ∀ j : ℕ, 1 ≤ j → n ≠ 1 + 3 * 2 ^ j) :
    T (2 * n) ≡ T n [ZMOD (2 : ℤ) ^ 6] := by
  sorry

end Arxiv.«2302.00757»
