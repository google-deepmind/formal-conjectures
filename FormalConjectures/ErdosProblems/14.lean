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
public import FormalConjecturesForMathlib.Analysis.Asymptotics.Basic
public import FormalConjecturesForMathlib.Combinatorics.Basic


/-!
# Erdős Problem 14

*References:*
- [erdosproblems.com/14](https://www.erdosproblems.com/14)
- [KK26] Liam Kruer and Jensen Kohlmeyer, *A uniform square-root lower bound for non-unique sums
  and a resolution of Erdős problem 14*, preprint, September 2026
  ([PDF](https://liamkruer.com/assets/work/conjectures/problems/erdos-14/paper/proof.pdf)).
-/

@[expose] public section

namespace Erdos14

open Asymptotics Filter


/--
The number of integers in $\{1,\ldots,N\}$ which are not representable in exactly one way
as the sum of two elements from $A$ (either because they are not representable at all, or
because they are representable in more than one way).
-/
noncomputable def nonUniqueSumCount (A : Set ℕ) (N : ℕ) : ℝ :=
  ((Set.Icc 1 N) \ (allUniqueSums A)).ncard

noncomputable def almostSquareRoot (ε : ℝ) (N : ℕ) : ℝ :=
  N ^ (1/2 - ε)

noncomputable def squareRoot (N : ℕ) : ℝ :=
  Real.sqrt N

/--
Let $A ⊆ \mathbb{N}$. Let $B ⊆ \mathbb{N}$ be the set of integers which are representable
in exactly one way as the sum of two elements from $A$. Is it true that for all
$\epsilon > 0$ and large $N$, $|\{1,\ldots,N\} \setminus B| \gg_\epsilon N^{1/2 - \epsilon}$?

The answer is yes: Kruer and Kohlmeyer [KK26] proved the stronger uniform lower bound
$|\{1,\ldots,N\} \setminus B| \gg N^{1/2}$ for every $A \subseteq \mathbb{N}$.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000033"]
theorem erdos_14.parts.i :
    ∀ A, ∀ ε > 0, nonUniqueSumCount A ≫ almostSquareRoot ε := by
  sorry

/--
Is it possible that $|\{1,\ldots,N\} \setminus B| = o(N^\frac{1}{2})$?

The answer is no: Kruer and Kohlmeyer [KK26] proved $|\{1,\ldots,N\} \setminus B| \gg N^{1/2}$
for every $A \subseteq \mathbb{N}$.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000033"]
theorem erdos_14.parts.ii :
    ¬ ∃ (A : Set ℕ), IsLittleO atTop (nonUniqueSumCount A) squareRoot := by
  sorry

end Erdos14
