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
# The density of the friendly numbers

The *abundancy index* of a positive integer $n$ is $\sigma(n) / n$, where $\sigma(n)$ is the sum
of the positive divisors of $n$. Two positive integers $m$ and $n$ are *friendly* if they have the
same abundancy index, and a positive integer is a **friendly number** if it has a friend other than
itself. Otherwise it is a *solitary number*. For example, $6$ and $28$ are friendly, since
$\sigma(6) / 6 = 2 = \sigma(28) / 28$, so both are friendly numbers.

Every friendly pair produces a positive proportion of friendly numbers, so the natural density of
the friendly numbers, if it exists, is positive. Anderson and Hickerson proposed that this density
is in fact $1$, or equivalently that the solitary numbers have density $0$. This conjecture is
still open.

The related questions of whether $10$ is solitary and whether some abundancy class (club) is
infinite are formalized in `FormalConjectures.Wikipedia.SolitaryNumber`.

*References:*
- [Wikipedia, Friendly number](https://en.wikipedia.org/wiki/Friendly_number)
- [Wikipedia, Solitary number](https://en.wikipedia.org/wiki/Solitary_number)
- [Wolfram MathWorld, Solitary Number](https://mathworld.wolfram.com/SolitaryNumber.html)
- Anderson, C. W. and Hickerson, D., *Friendly integers*, Amer. Math. Monthly 84 (1977), 65–66.
-/

@[expose] public section

open ArithmeticFunction.sigma

namespace FriendlyNumber

/--
Two positive integers $m$ and $n$ are *friendly* if they have the same abundancy index, that is
$\sigma(m) / m = \sigma(n) / n$, expressed via cross-multiplication to avoid rationals.
-/
def Friendly (m n : ℕ) : Prop := 0 < m ∧ 0 < n ∧ σ 1 m * n = σ 1 n * m

/--
A positive integer $n$ is a *friendly number* if it has a friend $m \ne n$, that is, a positive
integer $m \ne n$ with the same abundancy index.
-/
def IsFriendlyNumber (n : ℕ) : Prop := ∃ m, Friendly m n ∧ m ≠ n

/--
**Anderson–Hickerson conjecture.** Do the friendly numbers have natural density $1$?
Equivalently, do the solitary numbers have density $0$?
-/
@[category research open, question, AMS 11]
theorem friendly_numbers_density_one : {n : ℕ | IsFriendlyNumber n}.HasDensity 1 := by
  sorry

/-- $6$ and $28$ are friendly: $\sigma(6) / 6 = 12 / 6 = 2 = 56 / 28 = \sigma(28) / 28$. -/
@[category test, AMS 11]
theorem friendly_twentyEight_six : Friendly 28 6 :=
  ⟨by norm_num, by norm_num, by decide⟩

/-- $6$ is a friendly number, with friend $28$. -/
@[category test, AMS 11]
theorem isFriendlyNumber_six : IsFriendlyNumber 6 :=
  ⟨28, ⟨by norm_num, by norm_num, by decide⟩, by norm_num⟩

/-- $28$ is a friendly number, with friend $6$. -/
@[category test, AMS 11]
theorem isFriendlyNumber_twentyEight : IsFriendlyNumber 28 :=
  ⟨6, ⟨by norm_num, by norm_num, by decide⟩, by norm_num⟩

/--
$1$ is not a friendly number (it is solitary): if $\sigma(m) = m$ then $m = 1$, since for
$m > 1$ the divisors of $m$ include $1$ and $m$.
-/
@[category test, AMS 11]
theorem not_isFriendlyNumber_one : ¬ IsFriendlyNumber 1 := by
  rintro ⟨m, ⟨hm, -, h⟩, hne⟩
  rw [show σ 1 1 = 1 from by decide, one_mul, mul_one] at h
  have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm.ne'
  have h2 : m ∈ m.divisors := Nat.mem_divisors_self m hm.ne'
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hsum : ∑ d ∈ m.divisors, d = m := by
    rw [← ArithmeticFunction.sigma_one_apply, h]
  have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [hsum, Finset.sum_pair (Ne.symm hne)] at this
  omega

end FriendlyNumber
