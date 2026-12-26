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
# Mathoverflow 512617: Adjacent disjoint pairs among ordered subset sums

Let $x_1,\dots,x_k$ be independent and uniformly distributed on $[0,1]$. Order the sums
$X(S)=\sum_{i\in S}x_i$ over all $j$-element subsets $S$ increasingly, and let $N(k,j)$ be the
number of unordered pairs of disjoint $j$-element subsets whose sums are consecutive in this
ordering. A uniformly random ordering predicts $\mathbb E N(k,j)=\binom{k-j}{j}$.
The question asks for a lower bound of the same order, up to a constant factor, uniformly for
$j=\lfloor\beta k\rfloor$ with $\beta$ near $\beta_\star=(5-\sqrt5)/10$.

*References:*
- [mathoverflow/512617](https://mathoverflow.net/questions/512617).
- Asked by [*michaelmross*](https://mathoverflow.net/users/401617/michaelmross).
-/

@[expose] public section

namespace Mathoverflow512617

open MeasureTheory

/-- The joint law of $k$ independent random variables, each uniform on $[0,1]$. -/
noncomputable def cube (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The number of unordered pairs of disjoint $j$-element subsets whose sums are consecutive
among all sums of $j$-element subsets. Each pair is ordered by its sums. -/
noncomputable def N (k j : ℕ) (x : Fin k → ℝ) : ℕ :=
  let F := (Finset.univ : Finset (Fin k)).powersetCard j
  ((F ×ˢ F).filter fun p =>
    Disjoint p.1 p.2 ∧
    (∑ i ∈ p.1, x i) < (∑ i ∈ p.2, x i) ∧
    ∀ U ∈ F, ¬ ((∑ i ∈ p.1, x i) < (∑ i ∈ U, x i) ∧
      (∑ i ∈ U, x i) < (∑ i ∈ p.2, x i))).card

/-- Do there exist $c>0$ and $\varepsilon>0$ such that, for all sufficiently large $k$ and all
$\beta$ with $|\beta-(5-\sqrt5)/10|<\varepsilon$, writing $j=\lfloor\beta k\rfloor$,
$\mathbb E N(k,j)\ge c\binom{k-j}{j}$? -/
@[category research open, question, AMS 5 60]
theorem mathoverflow_512617 :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∀ β : ℝ, |β - (5 - Real.sqrt 5) / 10| < ε →
        let j := ⌊β * (k : ℝ)⌋₊
        c * ((k - j).choose j : ℝ) ≤ ∫ x, (N k j x : ℝ) ∂cube k := by
  sorry

end Mathoverflow512617
