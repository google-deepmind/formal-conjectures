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
# Mathoverflow 327958: Sums of minima and maxima as rational functions

Zhi-Wei Sun introduced sums of minima and maxima of fractional values, motivated by Dedekind
sums, and determined their exact values for at most three variables. He conjectured that for
every fixed number of variables these sums are rational functions on pairwise coprime inputs.

*References:*
- [mathoverflow/327958](https://mathoverflow.net/questions/327958).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- Zhi-Wei Sun, *Sums of minima and maxima*, Discrete Math. 257 (2002), 143–159.
-/

@[expose] public section

namespace Mathoverflow327958

/-- The sum of $\min\{r_1/h_1,\ldots,r_n/h_n\}$ over all integers $r_i$ with
$0\le r_i<h_i$, for $n=m+1\ge 1$. -/
def minSum {m : ℕ} (h : Fin (m + 1) → ℕ) : ℚ :=
  ∑ r ∈ Fintype.piFinset (fun i => Finset.range (h i)),
    Finset.univ.inf' Finset.univ_nonempty (fun i => (r i : ℚ) / (h i : ℚ))

/-- The sum of $\max\{r_1/h_1,\ldots,r_n/h_n\}$ over all integers $r_i$ with
$0\le r_i<h_i$, for $n=m+1\ge 1$. -/
def maxSum {m : ℕ} (h : Fin (m + 1) → ℕ) : ℚ :=
  ∑ r ∈ Fintype.piFinset (fun i => Finset.range (h i)),
    Finset.univ.sup' Finset.univ_nonempty (fun i => (r i : ℚ) / (h i : ℚ))

/-- The function $f$ agrees with a single rational function with rational coefficients on all
tuples of pairwise coprime positive integers. -/
def IsRationalOnPairwiseCoprime {n : ℕ} (f : (Fin n → ℕ) → ℚ) : Prop :=
  ∃ P Q : MvPolynomial (Fin n) ℚ, ∀ h : Fin n → ℕ,
    (∀ i, 0 < h i) → (Pairwise fun i j => Nat.Coprime (h i) (h j)) →
      MvPolynomial.eval (fun i => (h i : ℚ)) Q ≠ 0 ∧
      f h = MvPolynomial.eval (fun i => (h i : ℚ)) P /
        MvPolynomial.eval (fun i => (h i : ℚ)) Q

/-- For every fixed $n\ge 1$, are the sums of minima and of maxima rational functions of
$h_1,\ldots,h_n$ whenever $h_1,\ldots,h_n$ are pairwise coprime positive integers? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_327958 :
    ∀ m : ℕ, IsRationalOnPairwiseCoprime (minSum (m := m)) ∧
      IsRationalOnPairwiseCoprime (maxSum (m := m)) := by
  sorry

end Mathoverflow327958
