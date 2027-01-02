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
# Solitary Numbers


*References:*
- [Solitary number (Wikipedia)](https://en.wikipedia.org/wiki/Solitary_number)
- [Solitary number large clubs (Wikipedia)](https://en.wikipedia.org/wiki/Solitary_number#Large_clubs)
- [Friendly number — Density (Wikipedia)](https://en.wikipedia.org/wiki/Friendly_number#Density)
-/

@[expose] public section

open ArithmeticFunction.sigma

namespace SolitaryNumber

/--
Two positive integers $m$ and $n$ are friendly if they have the same abundancy index, that
is $\sigma(m) / m = \sigma(n) / n$, expressed via cross-multiplication to avoid rationals.
-/
def Friendly (m n : ℕ) : Prop := 0 < m ∧ 0 < n ∧ σ 1 m * n = σ 1 n * m

/--
A positive integer $n$ is solitary if every friend of $n$ is equal to $n$, i.e. its
abundancy class is the singleton $\{n\}$.
-/
def IsSolitary (n : ℕ) : Prop := 0 < n ∧ ∀ m, Friendly m n → m = n

/--
**Is 10 a solitary number?**  The smallest positive integer whose solitary status is
currently unresolved is $10$, with abundancy index $\sigma(10) / 10 = 9/5$.
-/
@[category research open, question, AMS 11]
theorem is_ten_solitary : IsSolitary 10 := by
  sorry

/--
**Existence of an infinite club.**  A *club* is an abundancy equivalence class, i.e.
the set of all positive integers friendly with a given $n$.  It is unknown whether any club
is infinite.
-/
@[category research open, question, AMS 11]
theorem infinite_club_exists :
    ∃ n, 0 < n ∧ {m : ℕ | Friendly m n}.Infinite := by
  sorry

/--
A *friendly number* is a positive integer $n$ that has a friend, i.e., there exists a positive
integer $m \ne n$ with the same abundancy index.
-/
def IsFriendlyNumber (n : ℕ) : Prop := ∃ m, Friendly m n ∧ m ≠ n

/--
**Anderson–Hickerson conjecture.** The friendly numbers have natural density $1$ (equivalently,
the solitary numbers have natural density $0$).
-/
@[category research open, AMS 11]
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

end SolitaryNumber
