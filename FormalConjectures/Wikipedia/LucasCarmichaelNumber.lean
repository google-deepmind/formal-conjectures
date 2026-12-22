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
public import FormalConjectures.Wikipedia.AgohGiuga

/-!
# Lucas–Carmichael numbers

A **Lucas–Carmichael number** is an odd, square-free composite number $n$ such that $p + 1$
divides $n + 1$ for every prime divisor $p$ of $n$ (\`OEIS A006972\`). This condition is the
analogue, with $-1$ replaced by $+1$, of Korselt's criterion for Carmichael numbers
(\`IsCarmichael\`).

The first few Lucas–Carmichael numbers are $399, 935, 2015, 2915, 4991, 5719, 7055, 8855, \dots$
The smallest is $399 = 3 \times 7 \times 19$: indeed $4$, $8$ and $20$ all divide $400$. Wright
proved in 2016 that there are infinitely many Lucas–Carmichael numbers. It is not known whether
any Lucas–Carmichael number is also a Carmichael number.

*References:*
- [Wikipedia, Lucas–Carmichael number](https://en.wikipedia.org/wiki/Lucas%E2%80%93Carmichael_number)
- [OEIS A006972](https://oeis.org/A006972)
- T. Wright, *There are infinitely many elliptic Carmichael numbers*,
  Bull. London Math. Soc. **50** (2018), 791–800.
-/

@[expose] public section

namespace LucasCarmichaelNumber

/--
A *Lucas–Carmichael number* is an odd, square-free composite number $n$ such that $p + 1 \mid n + 1$
for every prime $p$ dividing $n$.
-/
def IsLucasCarmichael (n : ℕ) : Prop :=
  n.Composite ∧ Odd n ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p + 1) ∣ (n + 1)

instance (n : ℕ) : Decidable (IsLucasCarmichael n) :=
  @decidable_of_iff _ _
    (show (n.Composite ∧ Odd n ∧ Squarefree n ∧
        ∀ p ∈ n.divisors, p.Prime → (p + 1) ∣ (n + 1)) ↔ IsLucasCarmichael n by
      unfold IsLucasCarmichael
      constructor
      · rintro ⟨hc, ho, hs, h⟩
        refine ⟨hc, ho, hs, fun p hp hpn => h p (Nat.mem_divisors.2 ⟨hpn, ?_⟩) hp⟩
        rintro rfl
        exact absurd hc.1 (by decide)
      · rintro ⟨hc, ho, hs, h⟩
        exact ⟨hc, ho, hs, fun p hpd hp => h p hp (Nat.dvd_of_mem_divisors hpd)⟩)
    inferInstance

/--
**Lucas–Carmichael numbers and Carmichael numbers.** Is there a number that is both a
Lucas–Carmichael number and a Carmichael number?
The formal statement below is the conjectured negative answer: no number is both.
-/
@[category research open, question, AMS 11]
theorem lucas_carmichael_and_carmichael :
    ∀ n : ℕ, IsLucasCarmichael n → ¬ IsCarmichael n := by
  sorry

/-- $399 = 3 \times 7 \times 19$ is the smallest Lucas–Carmichael number. -/
@[category test, AMS 11]
theorem isLucasCarmichael_399 : IsLucasCarmichael 399 := by
  decide +kernel

/-- $935 = 5 \times 11 \times 17$ and $2015 = 5 \times 13 \times 31$ are Lucas–Carmichael numbers. -/
@[category test, AMS 11]
theorem isLucasCarmichael_935_and_2015 :
    IsLucasCarmichael 935 ∧ IsLucasCarmichael 2015 := by
  decide +kernel

/-- $561$ is not a Lucas–Carmichael number, and neither is the prime cube $27$. -/
@[category test, AMS 11]
theorem not_isLucasCarmichael_561_and_27 :
    ¬ IsLucasCarmichael 561 ∧ ¬ IsLucasCarmichael 27 := by
  decide +kernel

/-- $561 = 3 \times 11 \times 17$ is the smallest Carmichael number, but it is not a
Lucas–Carmichael number, since $3 + 1 = 4$ does not divide $562$. -/
@[category test, AMS 11]
theorem isCarmichael_561_and_not_isLucasCarmichael :
    IsCarmichael 561 ∧ ¬ IsLucasCarmichael 561 := by
  refine ⟨?_, (by decide +kernel)⟩
  have hc : (561 : ℕ).Composite := by decide +kernel
  rw [AgohGiuga.korselts_criterion 561 hc]
  refine ⟨by decide +kernel, ?_⟩
  intro p hp hpd
  have hmem : p ∈ (561 : ℕ).primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpd, by norm_num⟩
  rw [show (561 : ℕ).primeFactors = {3, 11, 17} by decide +kernel] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl <;> decide +kernel

/-- $399$ is a Lucas–Carmichael number but not a Carmichael number, since $7 - 1 = 6$ does not
divide $398$. -/
@[category test, AMS 11]
theorem isLucasCarmichael_399_and_not_isCarmichael :
    IsLucasCarmichael 399 ∧ ¬ IsCarmichael 399 := by
  refine ⟨isLucasCarmichael_399, ?_⟩
  have hc : (399 : ℕ).Composite := by decide +kernel
  rw [AgohGiuga.korselts_criterion 399 hc]
  rintro ⟨-, h⟩
  have := h 7 (by decide) (by decide)
  revert this
  decide +kernel

end LucasCarmichaelNumber
