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
# A denominator for Rajchgot generating functions

William T. Dugan, Gayee Park and Jesse Selover,
*A note on enumerating permutations by their Rajchgot index*.

*References:*
- [arXiv:2612.29788v1, Conjecture 5.11](https://arxiv.org/pdf/2612.29788v1#page=17)
-/

@[expose] public section

namespace Arxiv.«2612.29788»

/-- For each position, subtract the maximum length of an increasing
subsequence starting there from the length of the entire suffix. -/
noncomputable def raj {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, (n - i.val -
    sSup {k : ℕ | ∃ S : Finset (Fin n), i ∈ S ∧ (∀ t ∈ S, i ≤ t) ∧
      StrictMonoOn w S ∧ S.card = k})

/-- The inversion number and the major index use zero-based positions,
so a descent at $i$ contributes $i+1$. -/
def stats {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ × ℕ :=
  ((∑ i, ((Finset.univ.filter fun j ↦ i < j ∧ w j < w i).card)),
   ∑ i, if ∃ j ∈ Finset.univ, i.val + 1 = j.val ∧ w j < w i then i.val + 1 else 0)

@[category test, AMS 5]
theorem reverse_stats : stats (Fin.revPerm : Equiv.Perm (Fin 3)) = (3, 3) := by
  decide +kernel

/--
Conjecture 5.11. For $i,j \ge 0$, let $V_{i,j}(x) = \sum_{n \ge 1} v_{i,j}(n)x^n$,
where $v_{i,j}(n)$ counts permutations $w \in S_n$ with
$\operatorname{raj}(w)-\operatorname{inv}(w)=i$ and $\operatorname{raj}(w)-\operatorname{maj}(w)=j$.
Then $(2x-1)^{i+1}(x-1)^j V_{i,j}(x)$ is a polynomial with integer coefficients.
-/
@[category research open, AMS 5]
theorem polynomial_numerator (i j : ℕ) :
    let V : PowerSeries ℤ := PowerSeries.mk fun n ↦ if n = 0 then 0 else
      ({w : Equiv.Perm (Fin n) | raj w = (stats w).1 + i ∧
        raj w = (stats w).2 + j}.ncard : ℤ)
    ∃ h : Polynomial ℤ, V * (2 * PowerSeries.X - 1) ^ (i + 1) *
      (PowerSeries.X - 1) ^ j = (h : PowerSeries ℤ) := by
  sorry

end Arxiv.«2612.29788»
