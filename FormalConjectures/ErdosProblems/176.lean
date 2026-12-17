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
# Erdős Problem 176

Write $N(k,\ell)$ for the least $N$ such that every $\{-1,1\}$-coloring of
$\{1,\ldots,N\}$ admits a $k$-term arithmetic progression whose sum has
absolute value at least $\ell$. Erdős asks whether $N(k,ck)$, $N(k,2)$ and
$N(k,\sqrt{k})$ are at most exponential in $k$.

The cubic forcing bounds in the
[Palomar registry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000047&version=1)
answer the constant and square-root threshold questions affirmatively. The exact
values below are from Lystad’s computational certificates [Ly26].

*References:*
- [erdosproblems.com/176](https://www.erdosproblems.com/176)
- [Sp73] Spencer, J. Solution to Problem P.185.
  Bull. Canad. Math. Soc. 16 (1973), 464.
- [Go26] Goss, M. J., Jr. The Parity Collapse and Entropy Drain: First Bounds
  on Erdős's Discrepancy Threshold N(k,2).
  [Zenodo](https://doi.org/10.5281/zenodo.20763838).
- [Ly26] Lystad, T. A. Erdős Problem 176 — exact small values of the discrepancy
  threshold N(k,2) with machine-checkable DRAT certificates (v1.3: split packaging).
  [Zenodo](https://doi.org/10.5281/zenodo.21840279) (version 1.3).
-/

@[expose] public section

open Set ENat

namespace Erdos176

/--
Every coloring of $\{1,\ldots,N\}$ by $\{-1,1\}$ has a $k$-term arithmetic
progression on which the absolute value of the sum is at least $\ell$.

`Set.IsAPOfLength` requires the progression to have exactly $k$ elements, so a
constant progression (common difference zero) does not qualify unless $k = 1$.

-/
def ForcesDiscrepancy (N k : ℕ) (ℓ : ℝ) : Prop :=
  ∀ f : Finset.Icc 1 N → ℤ, (∀ n, f n = -1 ∨ f n = 1) →
    ∃ P : Finset (Finset.Icc 1 N),
      ({(n : ℕ) | n ∈ P} : Set ℕ).IsAPOfLength k ∧
        ℓ ≤ |((∑ n ∈ P, f n : ℤ) : ℝ)|

/--
The least $N$ such that every $\{-1,1\}$-coloring of $\{1,\ldots,N\}$
forces discrepancy at least $\ell$ on a $k$-term arithmetic progression.
The value is `⊤` if no finite such $N$ exists.

The value is infinite when $\ell>k$. In particular, $k\ge2$ is required
for the constant threshold $\ell=2$.
-/
noncomputable def discrepancyAPNumber (k : ℕ) (ℓ : ℝ) : ℕ∞ :=
  sInf ((fun N : ℕ ↦ (N : ℕ∞)) '' {N : ℕ | ForcesDiscrepancy N k ℓ})

/--
For every meaningful proportional threshold $0 < c \leq 1$, is
$N(k,ck)$ at most exponential in $k$?

The source says "for any $c>0$". Values $c>1$ are impossible because a
$k$-term $\{-1,1\}$ sum has absolute value at most $k$, so the statement
records the nontrivial range and retains the boundary case $c=1$.
-/
@[category research open, question, AMS 5]
theorem erdos_176.parts.i :
    ∀ c : ℝ, 0 < c → c ≤ 1 → ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 2 ≤ k →
      discrepancyAPNumber k (c * k) ≤ (C ^ k : ℕ) := by
  sorry

/--
Is $N(k,2)$ at most exponential in $k$?

The restriction $k\ge2$ excludes the impossible length-one case. The registered
bound $N(k,2)\le50k^3$ answers this question affirmatively.
-/
@[category research solved, question, AMS 5]
theorem erdos_176.parts.ii :
    ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 2 ≤ k →
      discrepancyAPNumber k 2 ≤ (C ^ k : ℕ) := by
  sorry

/-- Is $N(k,\sqrt{k})$ at most exponential in $k$? -/
@[category research solved, question, AMS 5]
theorem erdos_176.parts.iii :
    ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 2 ≤ k →
      discrepancyAPNumber k (Real.sqrt k) ≤ (C ^ k : ℕ) := by
  sorry

/--
$N(13,2)=158$: there is an avoiding coloring at $N=157$, while the
$N=158$ instance is unsatisfiable. Both sides have exact machine-checkable
certificates in [Ly26].

-/
@[category research solved, AMS 5]
theorem erdos_176.variants.n_13_two : discrepancyAPNumber 13 2 = 158 := by
  sorry

/--
$N(15,2)=225$: there is an avoiding coloring at $N=224$, while the
$N=225$ instance is unsatisfiable. Both sides have exact machine-checkable
certificates in [Ly26].

-/
@[category research solved, AMS 5]
theorem erdos_176.variants.n_15_two : discrepancyAPNumber 15 2 = 225 := by
  sorry

end Erdos176
