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
# E.g.f. $A(x)$ with $\sum_{n \ge 0} (A(x)^n - x)^n / n! = 1$

The sequence is $a(n) = n!\,[x^n]\,A(x)$ for $n \ge 1$, where the e.g.f. $A(x)$ satisfies
$$\sum_{n \ge 0} \frac{(A(x)^n - x)^n}{n!} = 1.$$
The equation has exactly one solution in $\mathbb{Q}[[x]]$. This solution has $A(0) = 0$, so the
sum converges in the $x$-adic topology.

*References:*
- [A371710](https://oeis.org/A371710), Paul D. Hanna, 2024.
-/

@[expose] public section

namespace OeisA371710

open PowerSeries

/-- Hanna's equation $\sum_{n \ge 0} (A(x)^n - x)^n / n! = 1$. The infinite sum is taken
coefficientwise: for every $m$, the coefficient of $x^m$ in the partial sums $\sum_{n < N}$ equals
that of $1$ for all large $N$. -/
def IsSolution (A : ℚ⟦X⟧) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
    coeff m (∑ n ∈ Finset.range N', (n.factorial : ℚ)⁻¹ • (A ^ n - X) ^ n) = coeff m (1 : ℚ⟦X⟧)

/-- The coefficients $a(k) = k!\,[x^k]\,A(x)$ of an e.g.f. $A(x)$. -/
noncomputable def a (A : ℚ⟦X⟧) (k : ℕ) : ℚ := k.factorial * coeff k A

@[category test, AMS 5 11]
theorem a_1 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 1 = 1 := by
  sorry

@[category test, AMS 5 11]
theorem a_2 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 2 = -1 := by
  sorry

@[category test, AMS 5 11]
theorem a_3 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 3 = 7 := by
  sorry

@[category test, AMS 5 11]
theorem a_4 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 4 = -37 := by
  sorry

@[category test, AMS 5 11]
theorem a_5 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 5 = 371 := by
  sorry

/-- Exactly one $A(x) \in \mathbb{Q}[[x]]$ satisfies $\sum_{n \ge 0} (A(x)^n - x)^n / n! = 1$.

Proved by Wentao Li, with AI assistance. -/
@[category API, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000006"]
theorem existsUnique_isSolution : ∃! A : ℚ⟦X⟧, IsSolution A := by
  sorry

/-- Every solution has $A(0) = 0$, so $A(x) = \sum_{n \ge 1} a(n) x^n / n!$ as in the OEIS
entry.

Proved by Wentao Li, with AI assistance. -/
@[category API, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000006"]
theorem constantCoeff_eq_zero_of_isSolution (A : ℚ⟦X⟧) (hA : IsSolution A) :
    constantCoeff A = 0 := by
  sorry

/-- Every $a(m) = m!\,[x^m]\,A(x)$ is an integer.

Proved by Wentao Li, with AI assistance. -/
@[category API, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000006"]
theorem exists_a_eq_intCast (A : ℚ⟦X⟧) (hA : IsSolution A) (m : ℕ) : ∃ z : ℤ, a A m = z := by
  sorry

/--
"Conjecture: for n > 0, a(6*n + k) == [2,0,2,1,2,2] (mod 3) at k = [0,1,2,3,4,5], respectively."
- Paul D. Hanna, Apr 10 2024.

The statement also asserts that each $a(6n + k)$ is an integer.

Proved by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000006"]
theorem conjecture (A : ℚ⟦X⟧) (hA : IsSolution A) (n : ℕ) (hn : 0 < n) (k : Fin 6) :
    ∃ z : ℤ, a A (6 * n + (k : ℕ)) = z ∧ z ≡ ![2, 0, 2, 1, 2, 2] k [ZMOD 3] := by
  sorry

/-- A stronger form, which the OEIS entry does not state: modulo $3$, $a(m) \equiv 2$ for even
$m \ge 2$ and $a(m) \equiv 1 - m$ for odd $m \ge 3$. It implies the conjecture, and it also holds
for $2 \le m \le 5$.

Proved by Wentao Li, with AI assistance. -/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-16-000006"]
theorem conjecture.variants.strong (A : ℚ⟦X⟧) (hA : IsSolution A) (m : ℕ) (hm : 2 ≤ m) :
    ∃ z : ℤ, a A m = z ∧ (Even m → z ≡ 2 [ZMOD 3]) ∧ (Odd m → z ≡ 1 - m [ZMOD 3]) := by
  sorry

end OeisA371710

end
