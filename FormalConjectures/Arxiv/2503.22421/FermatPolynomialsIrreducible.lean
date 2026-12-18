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
# Irreducibility of $x^n + (1 - x)^n + a^n$

For odd $n > 1$, the polynomial $K_{a,n}(x) = x^n + (1 - x)^n + a^n$ has a rational root for some
rational $a \notin \{0, -1\}$ if and only if Fermat's Last Theorem fails for exponent $n$.
Karapetyan conjectures the stronger statement that these polynomials are irreducible over
$\mathbb{Q}$.

Karapetyan's original conjecture is stated without a parity condition on $n$, but it fails for even
$n$: for $n = 4$ and $a = 1$ one has $K_{1,4}(x) = 2 (x^2 - x + 1)^2$. In a follow-up paper,
Karapetyan and Hambardzumyan ask the revised yes-or-no Question 1.2: is $K_{a,n}$ irreducible over
$\mathbb{Q}$ for every $n > 1$ and every rational $a \notin \{0, 1, -1\}$? The excluded value
$a = 1$ is the one for which the quartic above is reducible. For odd $n$, $K_{1,n}$ equals $S_n(-x)$
in the notation of the follow-up, and Nanninga proved that it is irreducible for odd $n \ge 3$. This
file formalizes the revised question.

*Reference:* [arxiv/2503.22421](https://arxiv.org/abs/2503.22421)
**On a property of the polynomials $x^n + (1-x)^n + a^n$**
by *Hayk Karapetyan*

*Follow-up:* [arxiv/2510.00020](https://arxiv.org/abs/2510.00020), Question 1.2
by *Hayk Karapetyan and Ruben Hambardzumyan*
-/

@[expose] public section

namespace Arxiv.«2503.22421»

open Polynomial

/-- The polynomial $K_{a,n}(x) = x^n + (1 - x)^n + a^n$ over $\mathbb{Q}$. -/
noncomputable def K (a : ℚ) (n : ℕ) : ℚ[X] := X ^ n + (1 - X) ^ n + C (a ^ n)

/-- For $a = 1$ and $n = 4$, the polynomial $K_{a,n}$ is twice a square, which is why the revised
question excludes $a = 1$. -/
@[category test, AMS 11 12]
theorem K_one_four : K 1 4 = 2 * (X ^ 2 - X + 1) ^ 2 := by
  simp only [K, one_pow, map_one]
  ring

/-- **Question 1.2** of Karapetyan and Hambardzumyan: is $x^n + (1 - x)^n + a^n$ irreducible
over $\mathbb{Q}$ for every $n > 1$ and every rational $a \notin \{0, 1, -1\}$? A negative answer
would negate the whole universal statement. -/
@[category research open, question, AMS 11 12]
theorem irreducible_K :
    ∀ (a : ℚ), a ≠ 0 → a ≠ 1 → a ≠ -1 → ∀ n : ℕ, 1 < n → Irreducible (K a n) := by
  sorry

end Arxiv.«2503.22421»
