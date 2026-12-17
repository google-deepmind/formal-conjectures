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
# E.g.f. $A(x)$ with $1 = \sum_{n \ge 0} ((1+x)^n - A(x))^n / n!$

The sequence is $a(k) = k!\,[x^k]\,A(x)$, where the e.g.f. $A(x)$ satisfies
$$1 = \sum_{n \ge 0} \frac{((1+x)^n - A(x))^n}{n!}.$$
The sum converges in the $x$-adic topology. The equation has exactly one solution in
$\mathbb{Q}[[x]]$.

*References:*
- [A326097](https://oeis.org/A326097), Paul D. Hanna, 2019.
-/

@[expose] public section

namespace OeisA326097

open PowerSeries

/-- Hanna's equation $1 = \sum_{n \ge 0} (q(x)^n - A(x))^n / n!$ for a base series $q$.
The infinite sum is taken coefficientwise: for every $m$, the coefficient of $x^m$ in the partial
sums $\sum_{n < N}$ equals that of $1$ for all large $N$. -/
def IsSolution (q A : ℚ⟦X⟧) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
    coeff m (∑ n ∈ Finset.range N', (n.factorial : ℚ)⁻¹ • (q ^ n - A) ^ n) = coeff m (1 : ℚ⟦X⟧)

/-- The coefficients $a(k) = k!\,[x^k]\,A(x)$ of an e.g.f. $A(x)$. -/
noncomputable def a (A : ℚ⟦X⟧) (k : ℕ) : ℚ := k.factorial * coeff k A

@[category test, AMS 5 11]
theorem a_0 (A : ℚ⟦X⟧) (hA : IsSolution (1 + X) A) : a A 0 = 1 := by
  sorry

@[category test, AMS 5 11]
theorem a_1 (A : ℚ⟦X⟧) (hA : IsSolution (1 + X) A) : a A 1 = 1 := by
  sorry

@[category test, AMS 5 11]
theorem a_2 (A : ℚ⟦X⟧) (hA : IsSolution (1 + X) A) : a A 2 = 1 := by
  sorry

@[category test, AMS 5 11]
theorem a_3 (A : ℚ⟦X⟧) (hA : IsSolution (1 + X) A) : a A 3 = 11 := by
  sorry

@[category test, AMS 5 11]
theorem a_4 (A : ℚ⟦X⟧) (hA : IsSolution (1 + X) A) : a A 4 = 160 := by
  sorry

/-- Exactly one $A(x) \in \mathbb{Q}[[x]]$ satisfies
$1 = \sum_{n \ge 0} ((1+x)^n - A(x))^n / n!$.

Proved by Wentao Li, with AI assistance. -/
@[category API, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000002"]
theorem existsUnique_isSolution : ∃! A : ℚ⟦X⟧, IsSolution (1 + X) A := by
  sorry

/--
"a(4*n+2) = 1 (mod 2), otherwise the terms a(k) are even for k > 3 (conjecture)."
- Paul D. Hanna, Jun 06 2019.

This theorem is a slightly stronger form. It also shows that every $a(k)$ is an integer, and it
gives the parity of $a(0)$, $a(1)$ and $a(3)$: $a(k)$ is odd if and only if $k \in \{0, 1, 3\}$
or $k \equiv 2 \pmod 4$.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000002"]
theorem conjecture (A : ℚ⟦X⟧) (hA : IsSolution (1 + X) A) (k : ℕ) :
    ∃ z : ℤ, a A k = z ∧ (Odd z ↔ k = 0 ∨ k = 1 ∨ k = 3 ∨ k % 4 = 2) := by
  sorry

end OeisA326097

end
