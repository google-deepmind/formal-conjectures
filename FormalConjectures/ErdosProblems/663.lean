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
# Erdős Problem 663

*References:*
- [erdosproblems.com/663](https://www.erdosproblems.com/663)
- [BEGL96] Burr, S. A., Erdős, P., Graham, R. L., and Li, W. W.-C.,
  *Complete sequences of sets of integer powers*. Acta Arith. (1996), 133–138.
- [Er97e] Erdős, Paul, *Some of my favourite unsolved problems*.
  Math. Japon. (1997), 527–537.
-/

@[expose] public section

namespace Erdos663

open Filter Asymptotics
open scoped BigOperators

/-- Let $k \geq 2$, and let $q(n,k)$ denote the least prime which does not divide
$\prod_{1 \leq i \leq k}(n+i)$. Is it true that, if $k$ is fixed and $n$ is sufficiently
large, then $q(n,k) < (1+o(1))\log n$? -/
@[category research open, question, AMS 11]
theorem erdos_663 : ∀ k ≥ 2, ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop,
      let P : ℕ := ∏ i ∈ Finset.Icc 1 k, (n + i)
      ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
        (q : ℝ) < (1 + error n) * Real.log n := by
  sorry

/--
The stronger conjecture is that $q(n,k(n))<(1+o(1))\log n$ whenever
$k(n)=o(\log n)$ and $k(n)\geq 2$ for all sufficiently large $n$.

Nicolas Fernando Martini disproved this variant (Palomar PALOMAR-2026-12-19-000156, v1).
With $k(n) = \max(2, \lfloor 30 \log n / \log \log n \rfloor)$, there are arbitrarily large $n$
for which every prime not dividing $\prod_{1 \leq i \leq k(n)} (n + i)$ exceeds $2 \log n$.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000156&version=1"]
theorem erdos_663.variants.growing_k :
    ¬ ∀ k : ℕ → ℕ, (∀ᶠ n in atTop, 2 ≤ k n) →
      (fun n ↦ (k n : ℝ)) =o[atTop] (fun n ↦ Real.log n) →
        ∃ error : ℕ → ℝ, error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop,
          let P : ℕ := ∏ i ∈ Finset.Icc 1 (k n), (n + i)
          ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
            (q : ℝ) < (1 + error n) * Real.log n := by
  sorry

/-- A counterexample for a fixed $k \geq 2$ would also refute the varying parameter conjecture
by taking the constant function with value $k$. -/
@[category test, AMS 11]
theorem growing_k_of_not_erdos_663 (h : ¬ type_of% erdos_663) :
    type_of% erdos_663.variants.growing_k := by
  intro hgrow
  exact h fun k hk ↦ hgrow (fun _ ↦ k) (Eventually.of_forall fun _ ↦ hk)
    Real.isLittleO_const_log_atTop.natCast_atTop

-- TODO: Formalize the easy bound $q(n,k) < (1+o(1))k\log n$ recorded in the source.

end Erdos663
