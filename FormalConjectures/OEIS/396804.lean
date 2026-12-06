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
# E.g.f. $A(x)$ with $A(x) = x \exp(A^{\circ 4}(x))$

The sequence is $a(n) = n!\,[x^n]\,A(x)$ for $n \ge 1$, where the e.g.f. $A(x)$ satisfies
$A(0) = 0$ and
$$A(x) = x \exp(A^{\circ 4}(x)).$$
Here $A^{\circ 4} = A \circ A \circ A \circ A$ is the fourth compositional iterate of $A$. The
equation has exactly one solution in $\mathbb{Q}[[x]]$.

*References:*
- [A396804](https://oeis.org/A396804), Paul D. Hanna, 2026.
- [Re26] "Prime-power congruences for compositional tree series", research report in
  V. Reshetnikov's ProveIt repository,
  [compositional-tree-series-congruences](https://github.com/VladimirReshetnikov/ProveIt/tree/f2dc7045dc12b23c2e1c9c9c90d8e083d7449871/SetTheory/Cardinals/docs/reports/congruences-and-valuations/iterated-series/compositional-tree-series-congruences),
  September 2026.
-/

@[expose] public section

namespace OeisA396804

open PowerSeries

/-- The compositional iterate: `iterate A 0 = X` and `iterate A (k + 1) = A ∘ iterate A k`. -/
noncomputable def iterate (A : ℚ⟦X⟧) : ℕ → ℚ⟦X⟧
  | 0 => X
  | k + 1 => A.subst (iterate A k)

/-- The defining equation $A(x) = x \exp(A^{\circ 4}(x))$, normalized by $A(0) = 0$. -/
def IsSolution (A : ℚ⟦X⟧) : Prop :=
  constantCoeff A = 0 ∧ A = X * (exp ℚ).subst (iterate A 4)

/-- The coefficients $a(n) = n!\,[x^n]\,A(x)$ of an e.g.f. $A(x)$. -/
noncomputable def a (A : ℚ⟦X⟧) (n : ℕ) : ℚ := n.factorial * coeff n A

@[category test, AMS 5 11]
theorem a_1 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 1 = 1 := by
  sorry

@[category test, AMS 5 11]
theorem a_2 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 2 = 2 := by
  sorry

@[category test, AMS 5 11]
theorem a_3 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 3 = 27 := by
  sorry

@[category test, AMS 5 11]
theorem a_4 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 4 = 820 := by
  sorry

@[category test, AMS 5 11]
theorem a_5 (A : ℚ⟦X⟧) (hA : IsSolution A) : a A 5 = 41005 := by
  sorry

/-- Exactly one $A(x) \in \mathbb{Q}[[x]]$ satisfies $A(0) = 0$ and
$A(x) = x \exp(A^{\circ 4}(x))$.

Proved by Wentao Li, with AI assistance. -/
@[category API, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-14-000011"]
theorem existsUnique_isSolution : ∃! A : ℚ⟦X⟧, IsSolution A := by
  sorry

/--
"Conjecture: a(n) (mod 5) is never congruent to 3."
- Paul D. Hanna, Jun 09 2026.

The theorem also states that every $a(n)$ with $n \ge 1$ is an integer.

An informal proof is in [Re26]. The formal proof uses a different argument and is by Wentao Li,
with AI assistance.
-/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-14-000011"]
theorem conjecture_mod_five (A : ℚ⟦X⟧) (hA : IsSolution A) (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℤ, a A n = m ∧ m % 5 ≠ 3 := by
  sorry

end OeisA396804

end
