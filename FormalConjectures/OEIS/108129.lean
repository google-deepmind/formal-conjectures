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
# Riesel Problem

Riesel problem: let $k=2n-1$; then $a(n)$ is the smallest $m \ge 1$ such that
$k \cdot 2^m-1$ is prime, or $-1$ if no such prime exists.

*References:*
- [A108129](https://oeis.org/A108129)
- [Riesel, *Some large prime numbers* (1956), English translation](https://oeis.org/A076337/a076337.pdf)
-/

@[expose] public section

namespace OeisA108129
variable {m n : ℕ}

open Nat

open Classical in
/-- The primary defining sequence `a`.
Riesel problem: let $k=2n-1$; then $a(n)$ is the smallest $m \ge 1$ such that
$k \cdot 2^m-1$ is prime, or $-1$ if no such prime exists. -/
noncomputable def a (n : ℕ) : ℤ :=
  if n = 0 then 0
  -- Use classical choice to find the minimum, or return -1 if no such prime exists.
  else if h : ∃ m, m ≠ 0 ∧ ((2 * n - 1) * 2 ^ m - 1).Prime then
    Nat.find h
  else
    -1

@[category API, AMS 11]
lemma a_of_isLeast (hm : IsLeast {m | m ≠ 0 ∧ ((2 * n - 1) * 2 ^ m - 1).Prime} m) : a n = m := by
  have hn : n ≠ 0 := by
    rintro rfl
    simpa using hm.1
  rw [a, if_neg hn, dif_pos ⟨m, hm.1⟩, find_of_isLeast hm]

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := a_of_isLeast <| by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := a_of_isLeast <| by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := a_of_isLeast <| by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := a_of_isLeast <| by decide

/-- A covering congruence gives a proper divisor of the Riesel expression. -/
@[category API, AMS 11]
private theorem riesel_of_cover {m p q r : ℕ} (hr : m % q = r)
    (hq : 2 ^ q ≡ 1 [MOD p]) (hres : 509203 * 2 ^ r ≡ 1 [MOD p])
    (hp : 2 ≤ p) (hp' : p < 509202) : ¬ (509203 * 2 ^ m - 1).Prime := by
  have hm : m = r + q * (m / q) := by rw [← hr]; exact (Nat.mod_add_div m q).symm
  have hpow : 2 ^ m ≡ 2 ^ r [MOD p] := by
    conv_lhs => rw [hm, pow_add, pow_mul]
    simpa using (hq.pow (m / q)).mul_left (2 ^ r)
  have hprod := (hpow.mul_left 509203).trans hres
  have hpos : 0 < (2 : ℕ) ^ m := Nat.pow_pos (by decide)
  apply Nat.not_prime_of_dvd_of_lt _ hp (by omega)
  exact Nat.modEq_zero_iff_dvd.mp (by
    simpa using hprod.sub (by omega : 1 ≤ 509203 * 2 ^ m) (le_refl 1)
      (Nat.ModEq.refl 1))

/-- Riesel's covering congruences imply that $509203$ is a Riesel number. -/
@[category API, AMS 11]
theorem a_254602 : a 254602 = -1 := by
  have h : ¬ ∃ m : ℕ, m ≠ 0 ∧ (509203 * 2 ^ m - 1).Prime := by
    rintro ⟨m, _, hp⟩
    have hcover : m % 2 = 0 ∨ m % 4 = 1 ∨ m % 3 = 2 ∨ m % 12 = 7 ∨
        m % 8 = 7 ∨ m % 24 = 3 := by omega
    rcases hcover with h₂ | h₄ | h₃ | h₁₂ | h₈ | h₂₄
    · exact riesel_of_cover (p := 3) h₂ (by decide) (by decide) (by decide) (by decide) hp
    · exact riesel_of_cover (p := 5) h₄ (by decide) (by decide) (by decide) (by decide) hp
    · exact riesel_of_cover (p := 7) h₃ (by decide) (by decide) (by decide) (by decide) hp
    · exact riesel_of_cover (p := 13) h₁₂ (by decide) (by decide) (by decide) (by decide) hp
    · exact riesel_of_cover (p := 17) h₈ (by decide) (by decide) (by decide) (by decide) hp
    · exact riesel_of_cover (p := 241) h₂₄ (by decide) (by decide) (by decide) (by decide) hp
  exact if_neg (show (254602 : ℕ) ≠ 0 by decide) |>.trans (dif_neg h)

/--
It is conjectured that the integer $k = 509203$ is the smallest Riesel number,
that is, the first $n$ such that $a(n) = -1$ is $254602$.
-/
@[category research open, AMS 11]
theorem conjecture :
    a 254602 = -1 ∧ (∀ n : ℕ, 1 ≤ n ∧ n < 254602 → a n ≠ -1) := by
  sorry

end OeisA108129
