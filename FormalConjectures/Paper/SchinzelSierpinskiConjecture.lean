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
# The Schinzel–Sierpiński Conjecture

Nathanson [Na00, Chapter 8] records a conjecture attributed to Schinzel and Sierpiński: every
positive rational number $r \in \mathbb{Q}_{>0}$ can be expressed as a ratio of shifted primes:
$$
  r = \frac{p + 1}{q + 1}
$$
for some prime numbers $p$ and $q$. The declarations below formalize this existence statement
and its equivalent cross-multiplied form.

The original statement of Andrzej Schinzel and Wacław Sierpiński [ScSi58, p. 192, C₂.₁] is
stronger: every positive rational has infinitely many representations as
$(p + 1) / (q + 1)$, and infinitely many representations as $(p - 1) / (q - 1)$, with $p$ and $q$
prime.

This conjecture is implied by Schinzel's Hypothesis H (for the two linear polynomials
$a X - 1$ and $b X - 1$ after clearing common factors), but remains unconditionally open.

*References:*
- [ScSi58] A. Schinzel and W. Sierpiński, *Sur certaines hypothèses concernant les nombres
  premiers*, Acta Arith. 4 (1958), 185–208,
  [EuDML](https://eudml.org/doc/206115).
- [Na00] M. B. Nathanson, *Elementary Methods in Number Theory*, Chapter 8: Prime Numbers,
  as quoted in [MathOverflow: On a Conjecture of Schinzel and Sierpiński](https://mathoverflow.net/questions/53736/on-a-conjecture-of-schinzel-and-sierpinski).
-/

@[expose] public section

namespace SchinzelSierpinskiConjecture

/--
**The Schinzel–Sierpiński Conjecture**, in the existence-only form stated by Nathanson [Na00].

Every positive rational number $r > 0$ can be written in the form $r = (p + 1) / (q + 1)$
for some primes $p$ and $q$. This follows from the stronger original statement
[ScSi58, p. 192, C₂.₁], which asserts infinitely many prime-pair representations for each of the
shifts $+1$ and $-1$.
-/
@[category research open, AMS 11]
theorem schinzel_sierpinski_conjecture (r : ℚ) (hr : 0 < r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = ((p : ℚ) + 1) / ((q : ℚ) + 1) := by
  sorry

/--
**Integer-pair form of the Schinzel–Sierpiński Conjecture**, equivalent to the existence-only
form stated by Nathanson [Na00].

For all positive integers $a, b > 0$, there exist primes $p, q$ such that
$a (q + 1) = b (p + 1)$. The original statement [ScSi58, p. 192, C₂.₁] is stronger and asserts
infinitely many prime-pair representations for each of the shifts $+1$ and $-1$.
-/
@[category research open, AMS 11]
theorem schinzel_sierpinski_conjecture.variants.nat_pair (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a * (q + 1) = b * (p + 1) := by
  sorry

/-- Sanity check for $r = 1 = (2 + 1) / (2 + 1)$. -/
@[category test, AMS 11]
theorem schinzel_sierpinski_one :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (1 : ℚ) = ((p : ℚ) + 1) / ((q : ℚ) + 1) := by
  refine ⟨2, 2, by decide, by decide, by norm_num⟩

/-- Sanity check for $r = 2 = (5 + 1) / (2 + 1)$. -/
@[category test, AMS 11]
theorem schinzel_sierpinski_two :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 : ℚ) = ((p : ℚ) + 1) / ((q : ℚ) + 1) := by
  refine ⟨5, 2, by decide, by decide, by norm_num⟩

/-- Sanity check for $r = 3 / 2 = (5 + 1) / (3 + 1)$. -/
@[category test, AMS 11]
theorem schinzel_sierpinski_three_halves :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (3 / 2 : ℚ) = ((p : ℚ) + 1) / ((q : ℚ) + 1) := by
  refine ⟨5, 3, by decide, by decide, by norm_num⟩

end SchinzelSierpinskiConjecture
