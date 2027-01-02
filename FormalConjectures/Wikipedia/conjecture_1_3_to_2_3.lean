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
# The $\frac 1 3$–$\frac 2 3$ conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/1/3%E2%80%932/3_conjecture)
- [He26] S. Heilman, *The 1/3–2/3 conjecture by early prefixes and conditional insertion* (2026),
  [Hexagon 2612.02085](https://hexagonmath.org/2612.02085v2), Theorem 1.
-/

@[expose] public section

namespace Conjecture_1_3_to_2_3

/--
Does every finite partially ordered set that is not totally ordered
contain two elements $x$ and $y$ such that the probability that
$x$ appears before $y$ in a random linear extension is between $\frac 1 3$ and $\frac 2 3$?

The set of all total order extensions is represented as order preserving
bijections $P$ of $1, ..., n$.

The answer is yes: Heilman [He26] gives a proof, formalised in Lean.
-/
@[category research solved, question, AMS 6, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-02-000034"]
theorem conjecture_1_3_to_2_3 : ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·)) (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1/3) (2/3) := by
  sorry

end Conjecture_1_3_to_2_3
