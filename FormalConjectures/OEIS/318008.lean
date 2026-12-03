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
# G.f. $A(x)$ with $A(A(x - x^2)) = x + x^2$

The sequence is $a(n) = [x^n]\,A(x)$ for $n \ge 1$, where the g.f. $A(x)$ satisfies $A(0) = 0$
and
$$A(A(x - x^2)) = x + x^2.$$
The equation has exactly one solution in $\mathbb{Q}[[x]]$. It begins
$A(x) = x + x^2 + x^3 + 2x^4 + 4x^5 + \cdots$.

*References:*
- [A318008](https://oeis.org/A318008), Paul D. Hanna, 2018.
- [Hc26] hilbert-clavius, "Fourteen open OEIS parity conjectures proved where the mod-2
  reduction is degenerate", [OpenWitness post](https://www.openwitness.net/p/10125),
  October 25, 2026, item 6.
-/

@[expose] public section

namespace OeisA318008

open PowerSeries

/-- The defining equation $A(A(x - x^2)) = x + x^2$, for $A$ with $A(0) = 0$. The condition
$A(0) = 0$ matches the offset $1$ of the entry, and it makes both substitutions well defined. -/
def IsSolution (A : ℚ⟦X⟧) : Prop :=
  constantCoeff A = 0 ∧ A.subst (A.subst (X - X ^ 2 : ℚ⟦X⟧)) = X + X ^ 2

/-- The coefficients $a(n) = [x^n]\,A(x)$ of a g.f. $A(x)$. -/
noncomputable def a (A : ℚ⟦X⟧) (n : ℕ) : ℚ := coeff n A

@[category test, AMS 5 11]
theorem a_1 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 1 = 1 := by
  sorry

@[category test, AMS 5 11]
theorem a_2 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 2 = 1 := by
  sorry

@[category test, AMS 5 11]
theorem a_3 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 3 = 1 := by
  sorry

@[category test, AMS 5 11]
theorem a_4 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 4 = 2 := by
  sorry

@[category test, AMS 5 11]
theorem a_5 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 5 = 4 := by
  sorry

/-- Exactly one $A(x) \in \mathbb{Q}[[x]]$ satisfies $A(0) = 0$ and $A(A(x - x^2)) = x + x^2$.

Proved by Wentao Li, with AI assistance. -/
@[category API, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000113"]
theorem existsUnique_isSolution : ∃! A : ℚ⟦X⟧, IsSolution A := by
  sorry

/--
"a(2^k-1) = 1 (mod 2) and a(2^(k+1)-2) = 1 (mod 2) for k >= 1, and a(n) is even elsewhere
(conjecture)."
- Paul D. Hanna, Sep 07 2018.

The theorem also states that every $a(n)$ is an integer.

An earlier informal proof by the same route is item 6 of [Hc26]. The formal proof is by Wentao Li,
with AI assistance.
-/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000113"]
theorem parity_conjecture (A : ℚ⟦X⟧) (hA : IsSolution A) (n : ℕ) :
    ∃ z : ℤ, a A n = z ∧ (Odd z ↔ ∃ k ≥ 1, n = 2 ^ k - 1 ∨ n = 2 ^ (k + 1) - 2) := by
  sorry

end OeisA318008

end
