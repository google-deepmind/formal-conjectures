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
# Sums of two primes of the form $4k + 1$

Every number $n \equiv 2 \pmod 4$ other than $2, 6, 14, 38, 62$ is conjectured to be a sum of two
primes $p \equiv q \equiv 1 \pmod 4$. This is part (iv) of Conjecture 1.2 of Martin, who checked
it up to $10^8$. The five exceptions are OEIS A071636.

Euler asked the same question in 1780, counting $1$ among the numbers $4k + 1$, because a positive
answer would give a proof of the four-square theorem from Fermat's two-square theorem. He checked
it up to $110$ and declined to rely on it, "etiamsi fortasse certum sit et aliquando rigida
demonstratione confirmari queat" (§5).

*References:*
- [Ma22] K. Martin, *Refined Goldbach conjectures with primes in progressions*, Exp. Math. **31**
  (2022), 226–232, [arXiv:1806.00946](https://arxiv.org/abs/1806.00946).
- [Eu1784] L. Euler, *De inductione ad plenam certitudinem evehenda* (E566), Acta Academiae
  Scientiarum Imperialis Petropolitanae 1780: II (1784), 38–48, §§2–5,
  [Euler Archive](https://scholarlycommons.pacific.edu/euler-works/566/).
- [OEIS A071636](https://oeis.org/A071636)
-/

@[expose] public section

namespace Arxiv.«1806.00946»

/-- **Conjecture 1.2 (iv)** [Ma22]: every $n \equiv 2 \pmod 4$ other than $2, 6, 14, 38, 62$ is a
sum of two primes $p, q$ with $p \equiv q \equiv 1 \pmod 4$. -/
@[category research open, AMS 11]
theorem goldbach_four_mul_add_one (n : ℕ) (hn : n % 4 = 2)
    (hn' : n ∉ ({2, 6, 14, 38, 62} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 1 ∧ q % 4 = 1 ∧ p + q = n := by
  sorry

/-- Euler's form [Eu1784, §3]: every $n \equiv 2 \pmod 4$ is a sum of two numbers, each equal to
$1$ or to a prime $p \equiv 1 \pmod 4$. -/
@[category research open, AMS 11]
theorem goldbach_four_mul_add_one.variants.euler (n : ℕ) (hn : n % 4 = 2) :
    ∃ p q : ℕ, (p = 1 ∨ p.Prime ∧ p % 4 = 1) ∧ (q = 1 ∨ q.Prime ∧ q % 4 = 1) ∧
      p + q = n := by
  sorry

/-- The conjecture of [Ma22] implies Euler's form: each of the five exceptions is $1$ plus a
prime $p \equiv 1 \pmod 4$. -/
@[category test, AMS 11]
theorem goldbach_four_mul_add_one.variants.euler_of_martin
    (h : type_of% goldbach_four_mul_add_one) :
    type_of% goldbach_four_mul_add_one.variants.euler := by
  intro n hn
  by_cases hn' : n ∈ ({2, 6, 14, 38, 62} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hn'
    rcases hn' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 1, by norm_num⟩
    · exact ⟨1, 5, by norm_num⟩
    · exact ⟨1, 13, by norm_num⟩
    · exact ⟨1, 37, by norm_num⟩
    · exact ⟨1, 61, by norm_num⟩
  · obtain ⟨p, q, hp, hq, hp4, hq4, rfl⟩ := h n hn hn'
    exact ⟨p, q, .inr ⟨hp, hp4⟩, .inr ⟨hq, hq4⟩, rfl⟩

end Arxiv.«1806.00946»
