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
# Zumkeller numbers and half-Zumkeller numbers

A **Zumkeller number** (`OEIS A083207`) is a positive integer whose divisors can be partitioned
into two disjoint sets with equal sums. A **half-Zumkeller number** (`OEIS A246198`) is a positive
integer whose proper divisors (all divisors except the number itself) can be partitioned into two
disjoint sets with equal sums.

Every even half-Zumkeller number is a Zumkeller number. The converse is an open problem of Clark,
Dalzell, Holliday, Leach, Liatti and Walsh (2008): **is every even Zumkeller number
half-Zumkeller?** Rao and Peng verified it for all $n < 7.23 \times 10^9$. The hypothesis that $n$
is even is needed: the smallest odd Zumkeller number, $945$, is not half-Zumkeller.

*References:*
- [OEIS A083207](https://oeis.org/A083207)
- [OEIS A246198](https://oeis.org/A246198)
- K. P. S. Bhaskara Rao and Y. Peng, *On Zumkeller numbers*, J. Number Theory **133** (2013),
  1135–1155, [arXiv:0912.0052](https://arxiv.org/abs/0912.0052) (Section 5, Problem 1).
-/

@[expose] public section

namespace ZumkellerNumber

/--
A positive integer $n$ is a *Zumkeller number* if its divisors can be partitioned into two disjoint
sets with equal sums, i.e. some set $s$ of divisors of $n$ has the same sum as the remaining
divisors.
-/
def IsZumkeller (n : ℕ) : Prop :=
  0 < n ∧ ∃ s ⊆ n.divisors, ∑ d ∈ s, d = ∑ d ∈ n.divisors \ s, d

/--
A positive integer $n$ is a *half-Zumkeller number* if its proper divisors can be partitioned into
two disjoint sets with equal sums.
-/
def IsHalfZumkeller (n : ℕ) : Prop :=
  0 < n ∧ ∃ s ⊆ n.properDivisors, ∑ d ∈ s, d = ∑ d ∈ n.properDivisors \ s, d

instance (n : ℕ) : Decidable (IsZumkeller n) :=
  inferInstanceAs (Decidable (0 < n ∧ ∃ s ⊆ n.divisors,
    ∑ d ∈ s, d = ∑ d ∈ n.divisors \ s, d))

instance (n : ℕ) : Decidable (IsHalfZumkeller n) :=
  inferInstanceAs (Decidable (0 < n ∧ ∃ s ⊆ n.properDivisors,
    ∑ d ∈ s, d = ∑ d ∈ n.properDivisors \ s, d))

/--
**Clark–Dalzell–Holliday–Leach–Liatti–Walsh conjecture.** Is every even Zumkeller number a
half-Zumkeller number?
-/
@[category research open, question, AMS 11]
theorem even_zumkeller_isHalfZumkeller :
    ∀ n : ℕ, Even n → IsZumkeller n → IsHalfZumkeller n := by
  sorry

/-- $6$ is a Zumkeller number: its divisors $\{1, 2, 3, 6\}$ split as $\{6\}$ and
$\{1, 2, 3\}$. -/
@[category test, AMS 11]
theorem isZumkeller_six : IsZumkeller 6 := by
  decide +kernel

/-- $6$ is a half-Zumkeller number: its proper divisors $\{1, 2, 3\}$ split as $\{3\}$ and
$\{1, 2\}$. -/
@[category test, AMS 11]
theorem isHalfZumkeller_six : IsHalfZumkeller 6 := by
  decide +kernel

/-- $12$ is a Zumkeller number: its divisors $\{1, 2, 3, 4, 6, 12\}$ split as $\{12, 2\}$ and
$\{1, 3, 4, 6\}$. -/
@[category test, AMS 11]
theorem isZumkeller_twelve : IsZumkeller 12 := by
  decide +kernel

/-- $12$ is a half-Zumkeller number: its proper divisors $\{1, 2, 3, 4, 6\}$ split as
$\{2, 6\}$ and $\{1, 3, 4\}$. -/
@[category test, AMS 11]
theorem isHalfZumkeller_twelve : IsHalfZumkeller 12 := by
  decide +kernel

/-- $945$ is an odd Zumkeller number but not a half-Zumkeller number, so the conjecture needs the
hypothesis that $n$ is even. The divisors of $945$ split as $\{945, 15\}$ and the rest, while
the proper divisors of $945$ sum to $975$, which is odd. -/
@[category test, AMS 11]
theorem isZumkeller_945_not_isHalfZumkeller : IsZumkeller 945 ∧ ¬ IsHalfZumkeller 945 := by
  refine ⟨⟨by norm_num, {945, 15}, by decide +kernel⟩, ?_⟩
  rintro ⟨-, s, hs, hsum⟩
  have h1 : ∑ d ∈ s, d + ∑ d ∈ (945 : ℕ).properDivisors \ s, d =
      ∑ d ∈ (945 : ℕ).properDivisors, d := by rw [← Finset.sum_sdiff hs, add_comm]
  have h2 : ∑ d ∈ (945 : ℕ).properDivisors, d = 975 := by decide +kernel
  omega

/-- $225$ is a half-Zumkeller number but not a Zumkeller number. The proper divisors of $225$
split as $\{75, 9, 5\}$ and the rest, while the divisors of $225$ sum to $403$, which is odd. -/
@[category test, AMS 11]
theorem isHalfZumkeller_225_not_isZumkeller : IsHalfZumkeller 225 ∧ ¬ IsZumkeller 225 := by
  refine ⟨⟨by norm_num, {75, 9, 5}, by decide +kernel⟩, ?_⟩
  rintro ⟨-, s, hs, hsum⟩
  have h1 : ∑ d ∈ s, d + ∑ d ∈ (225 : ℕ).divisors \ s, d =
      ∑ d ∈ (225 : ℕ).divisors, d := by rw [← Finset.sum_sdiff hs, add_comm]
  have h2 : ∑ d ∈ (225 : ℕ).divisors, d = 403 := by decide +kernel
  omega

end ZumkellerNumber
