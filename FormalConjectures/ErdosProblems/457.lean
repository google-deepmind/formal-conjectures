/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 457

*Reference:* [erdosproblems.com/457](https://www.erdosproblems.com/457)
-/

@[expose] public section

namespace Erdos457

set_option linter.style.formal_proof_palomar false in
/--
Is there some $\epsilon > 0$ such that there are infinitely
many $n$ where all primes $p \le (2 + \epsilon) \log n$ divide
$$
  \prod_{1 \le i \le \log n} (n + i)?
$$

This was formalized in Lean by Baretto and van Doorn using Aristotle.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at "https://github.com/Woett/Lean-files/blob/main/ErdosProblem457.lean"]
theorem erdos_457 : ∃ ε > (0 : ℝ),
    { (n : ℕ) | ∀ (p : ℕ), p ≤ (2 + ε) * Real.log n → p.Prime →
      p ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i) }.Infinite := by
  sorry

/-- Let $q(n, k)$ denote the least prime which does not divide
$\prod_{1 \le i \le k}(n + i)$. -/
noncomputable abbrev q (n : ℕ) (k : ℝ) : ℕ :=
    Nat.find (Nat.exists_prime_not_dvd (n := ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i))
      (Finset.prod_ne_zero_iff.2 fun a ha => by aesop))

/--
More generally, let $q(n, k)$ denote the least prime which
does not divide $\prod_{1 \le i \le k}(n + i)$. This
problem asks whether $q(n, \log n) \ge (2 + \epsilon) \log n$
infinitely often.

This follows from `erdos_457`: if every prime $p \le (2 + \epsilon) \log n$
divides $\prod_{1 \le i \le \log n} (n + i)$, then $q(n, \log n)$, the least
prime not dividing this product, must exceed $(2 + \epsilon) \log n$.
-/
@[category research solved, question, AMS 11]
theorem erdos_457.variants.qnk : ∃ ε > (0 : ℝ),
    { (n : ℕ) | (2 + ε) * Real.log n ≤ q n (Real.log n) }.Infinite := by
  obtain ⟨ε, hε, hinf⟩ := erdos_457
  refine ⟨ε, hε, hinf.mono ?_⟩
  intro n hn
  by_contra h
  obtain ⟨hp, hndvd⟩ : (q n (Real.log n)).Prime ∧
      ¬q n (Real.log n) ∣ ∏ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, (n + i) :=
    Nat.find_spec (Nat.exists_prime_not_dvd (Finset.prod_ne_zero_iff.2 fun a ha => by aesop))
  exact hndvd (hn _ (not_le.1 h).le hp)

/--
Taking $n$ to be the product of primes
between $\log n$ and $(2 + o(1)) \log n$ gives an example where
$$
  q(n, \log n) \ge (2 + o(1)) \log n.
$$
Can one prove that $q(n, \log n) < (1 - \epsilon) (\log n)^2$
for all large $n$ and some $\epsilon > 0$?
-/
@[category research open, question, AMS 11]
theorem erdos_457.variants.one_sub : ∃ ε > (0 : ℝ),
    ∀ᶠ n in Filter.atTop, q n (Real.log n) < (1 - ε) * Real.log n ^ 2 := by
  sorry

/--
The upper bound
$$
  q(n, \log n) \le (1 + o(1)) (\log n)^2
$$
is noted at [erdosproblems.com/1181](https://www.erdosproblems.com/1181): every prime below
$q(n, k)$ divides $\prod_{1 \le i \le k}(n + i)$, so their product is at most this product.
Erdős states the bound $q(n, k) < (1 + o(1)) k \log n$ in
[Er79d, p. 78, (10)](https://www.renyi.hu/~p_erdos/1979-23.pdf#page=8), and the case
$k = \lfloor \log n \rfloor$ gives this bound. The constant $1$ uses the prime number theorem.

[Er79d] Erdős, P., *Some unconventional problems in number theory*. Acta Math. Acad. Sci.
Hungar. 33 (1979), 71–80.
-/
@[category research solved, AMS 11]
theorem erdos_457.variants.upper : ∃ error : ℕ → ℝ,
    error =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in Filter.atTop,
      (q n (Real.log n) : ℝ) ≤ (1 + error n) * Real.log n ^ 2 := by
  sorry

end Erdos457
