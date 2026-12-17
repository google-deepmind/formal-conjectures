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
# Erdős Problem 343

*References:*
- [erdosproblems.com/343](https://www.erdosproblems.com/343)
- [SzVu06] Szemerédi, E. and Vu, V., *Long arithmetic progressions in sumsets:
  thresholds and bounds*. J. Amer. Math. Soc. (2006), 119–169.
  [Theorem 6.3](https://arxiv.org/pdf/math/0507539).
-/

@[expose] public section

open Filter

namespace Erdos343

/-- Number of elements of a multiset, counted with multiplicity, in $[1,N]$. -/
def intervalCount (A : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, A n

/-- Finite subsums of a multiset represented by its multiplicity function. -/
def subsetSums (A : ℕ → ℕ) : Set ℕ :=
  {s | ∃ B : ℕ →₀ ℕ, (∀ n, B n ≤ A n) ∧ s = ∑ n ∈ B.support, B n * n}

/--
Szemerédi and Vu [SzVu06, Theorem 6.3] proved that there is a universal constant $C>0$
such that every multiset of positive integers with counting function at least $CN$
for all sufficiently large $N$ has an infinite arithmetic progression among its finite subsums.
The constant is chosen before the multiset.
-/
@[category research solved, AMS 11]
theorem erdos_343 :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ → ℕ,
      (∀ᶠ N : ℕ in Filter.atTop, C * N ≤ intervalCount A N) →
        ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, a + k * d ∈ subsetSums A := by
  sorry

end Erdos343
