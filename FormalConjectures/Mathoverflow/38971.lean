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
# Mathoverflow 38971: Linear bounds for powers with small decimal digit sums

Let $S(m)$ be the sum of the decimal digits of $m$. Fix an integer $a \ge 2$ that is not a power
of $10$. By Senge and Straus, for every $s$ there are only finitely many $k$ with
$S(a^k) \le s$. Let $f_a(s)$ be the largest such $k$. This file asks whether $f_a(s)$ is always
bounded by a linear function of $s$.

*References:*
- [mathoverflow/38971](https://mathoverflow.net/questions/38971).
- [SeSt71] H. G. Senge and E. G. Straus, *PV-numbers and sets of multiplicity*,
  Proceedings of the Washington State University Conference on Number Theory (1971), 55–67.
- [St80] C. L. Stewart, *On the representation of an integer in two different bases*,
  J. Reine Angew. Math. 319 (1980), 63–72.
-/

@[expose] public section

namespace Mathoverflow38971

/-- The largest exponent $k$ such that the decimal digit sum of $a^k$ is at most $s$,
or $0$ if there is no such exponent. -/
noncomputable def largestExponent (a s : ℕ) : ℕ :=
  sSup {k : ℕ | (Nat.digits 10 (a ^ k)).sum ≤ s}

/-- For every integer $a \ge 2$ that is not a power of $10$, is the largest $k$ with
$S(a^k) \le s$ bounded by a linear function of $s$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_38971 :
    ∀ a : ℕ, 2 ≤ a → (¬ ∃ j : ℕ, a = 10 ^ j) →
      ∃ C D : ℕ, ∀ s : ℕ, largestExponent a s ≤ C * s + D := by
  sorry

end Mathoverflow38971
