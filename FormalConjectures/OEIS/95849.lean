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
# OEIS A095849

Numbers $j$ where $\sigma_k(j)$ increases to a record for all real values of $k$.
For any value of $k$, $\sigma_k(j) > \sigma_k(m)$ for all $m < j$, where the function
$\sigma_k(j)$ is the sum of the $k$-th powers of all divisors of $j$.
Conjecture: a number is in this sequence if and only if it is in both A002182 and A095848.

*References:*
- [OEIS A095849](https://oeis.org/A095849)
-/

@[expose] public section

namespace OeisA095849

/-- The sum of the $k$-th powers of all divisors of $j$. -/
noncomputable def sigmaR (k : ℝ) (j : ℕ) : ℝ :=
  (Finset.sum (Nat.divisors j) (fun d => Real.rpow (d : ℝ) k))

/-- Predicate indicating that $j$ is a record for the function $\sigma_k$. -/
def IsRecord (k : ℝ) (j : ℕ) : Prop :=
  0 < j ∧ ∀ m : ℕ, 0 < m → m < j → sigmaR k m < sigmaR k j

/-- A number $j$ is "highly composite" if it is a record for $\sigma_0$. -/
def IsHighlyComposite (j : ℕ) : Prop := IsRecord 0 j

/-- A number $j$ is "deeply composite" if it is a record for all $k$ below some threshold $K$. -/
def IsDeeplyComposite (j : ℕ) : Prop := ∃ K : ℝ, ∀ k : ℝ, k < K → IsRecord k j

/--
The conjecture states that $j$ is a record for all real $k$ if and only if
it is highly composite and deeply composite.
-/
@[category research open, AMS 11]
theorem oeis_a095849_conjecture :
    ∀ j : ℕ, (∀ k : ℝ, IsRecord k j) ↔ (IsHighlyComposite j ∧ IsDeeplyComposite j) := by
  sorry

end OeisA095849
