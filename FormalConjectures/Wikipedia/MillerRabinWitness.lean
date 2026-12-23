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
# The size of the least Miller--Rabin witness

For an odd composite number $n$, write $n - 1 = 2^s d$ with $d$ odd. A positive integer $a$ is a
*witness* for $n$ if $n \nmid a$ and neither $a^d \equiv 1 \pmod n$ nor
$a^{2^i d} \equiv -1 \pmod n$ for some $0 \le i < s$. That is, $n$ is not a strong pseudoprime to
the base $a$. Let $w(n)$ be the least witness for $n$.

The Miller--Rabin test with the bases $2, 3, \ldots, B$ is a deterministic primality test for
all $n$ below some bound exactly when $w(m) \le B$ for all odd composite $m$ below it. No finite
set of bases works for all $n$.

Alford, Granville and Pomerance show that $w(n)$ is unbounded. They argue heuristically that the
maximal order of $w(n)$ is $c \log n \log\log n$ for some constant $c$. Equivalently, let $W(N)$ be
the largest $w(m)$ over odd composite $m \le N$. Then $W(N) = \Theta(\log N \log \log N)$.
This file formalizes that order-of-growth prediction. The final conjecture in Section 3 of
[AGP94](https://math.dartmouth.edu/~carlp/PDF/reliable.pdf#page=12) gives a more precise upper
bound with leading constant $1 / \log 4$.
Under the Generalized Riemann Hypothesis one has $w(n) \ll (\log n)^2$ ([AGP94], equation (3));
the statement below is much stronger.

*References:*
- [AGP94] W. R. Alford, A. Granville and C. Pomerance, *On the difficulty of finding reliable
  witnesses*, Algorithmic Number Theory (ANTS-I), LNCS 877, Springer (1994), 1--16,
  [PDF](http://www.math.dartmouth.edu/~carlp/PDF/reliable.pdf). The conjectured order of
  magnitude is stated in the introduction and argued in Section 3.
- [Wikipedia: Miller--Rabin primality test](https://en.wikipedia.org/wiki/Miller%E2%80%93Rabin_primality_test),
  section "Testing against small sets of bases".
-/

@[expose] public section

open Filter Real

namespace MillerRabinWitness

/-- `a` is a *witness* for `n`: `n ∤ a` and `n` is not a strong pseudoprime to the base `a`.
Here `n - 1 = 2 ^ s * d` with `d` odd. -/
def IsWitness (n a : ℕ) : Prop :=
  ¬ n ∣ a ∧
    let s := (n - 1).factorization 2
    let d := (n - 1) / 2 ^ s
    ¬ (a ^ d ≡ 1 [MOD n] ∨ ∃ i < s, a ^ (2 ^ i * d) ≡ n - 1 [MOD n])

/-- The least witness for `n`. It is `0` if `n` has no positive witness. -/
noncomputable def leastWitness (n : ℕ) : ℕ :=
  sInf {a : ℕ | 0 < a ∧ IsWitness n a}

/-- The largest least witness over the odd composite numbers up to `N`. -/
noncomputable def maxLeastWitness (N : ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.Icc 3 N).filter fun m => Odd m ∧ ¬ m.Prime).sup leastWitness

/-- Sanity check: `2` is a witness for `9`. -/
@[category test, AMS 11]
theorem isWitness_two_nine : IsWitness 9 2 := by
  unfold IsWitness
  decide +kernel

/-- Sanity check: `2` is not a witness for the strong pseudoprime `2047 = 23 * 89`. -/
@[category test, AMS 11]
theorem not_isWitness_two_2047 : ¬ IsWitness 2047 2 := by
  unfold IsWitness
  decide +kernel

/-- Sanity check: `3` is a witness for `2047`. -/
@[category test, AMS 11]
theorem isWitness_three_2047 : IsWitness 2047 3 := by
  unfold IsWitness
  decide +kernel

/--
**Maximal order of the least Miller--Rabin witness.**
There are constants $0 < c_1 \le c_2$ such that for all large $N$, the largest least witness
$W(N)$ over odd composite numbers $m \le N$ satisfies
$c_1 \log N \log \log N \le W(N) \le c_2 \log N \log \log N$.
-/
@[category research open, AMS 11]
theorem maxLeastWitness_order :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ᶠ N : ℕ in atTop,
      c₁ * Real.log N * Real.log (Real.log N) ≤ (maxLeastWitness N : ℝ) ∧
      (maxLeastWitness N : ℝ) ≤ c₂ * Real.log N * Real.log (Real.log N) := by
  sorry

/-- Lower bound half of `maxLeastWitness_order`. -/
@[category research open, AMS 11]
theorem maxLeastWitness_order.variants.lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * Real.log N * Real.log (Real.log N) ≤ (maxLeastWitness N : ℝ) := by
  sorry

/-- Upper bound half of `maxLeastWitness_order`. -/
@[category research open, AMS 11]
theorem maxLeastWitness_order.variants.upper :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (maxLeastWitness N : ℝ) ≤ c * Real.log N * Real.log (Real.log N) := by
  sorry

end MillerRabinWitness
