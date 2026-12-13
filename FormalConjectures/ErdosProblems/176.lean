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

*Reference:* [erdosproblems.com/176](https://www.erdosproblems.com/176)

Let $N(k, \ell)$ be the least $N$ such that every $f : \{1, \dots, N\} \to \{-1, 1\}$ admits a
$k$-term arithmetic progression $P \subseteq \{1, \dots, N\}$ with
$\left|\sum_{n \in P} f(n)\right| \ge \ell$. Find good upper bounds for $N(k, \ell)$.
Is it true that for every $c > 0$ there is $C > 1$ with $N(k, ck) \le C^k$?
What about $N(k, 2) \le C^k$ or $N(k, \sqrt{k}) \le C^k$?

The two cubic forcing bounds below are verified in the linked Palomar entry by a second-moment
argument. The first implies the exponential bound for $N(k,2)$ when $k\ge2$ (the $k=1$ case is
impossible).

The linear-threshold question has a negative answer as stated: at $c=1$, the discrepancy
condition is equivalent to finding a monochromatic progression. Thus $N(k,k)$ is the
two-colour van der Waerden number, which has a
[superexponential lower bound](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026/paper.pdf).

For the exact square-root threshold, Bo Cowgill observed that taking
$c=\sqrt{1-1/(2k)}$ in the second bound gives $m=4k$. The squared integer discrepancy is then
at least $k-1/2$, hence at least $k$. Consequently $N(k,\sqrt{k})\le64k^5\le64^k$ for
$k\ge1$. See also [Kenta Kitamura's separate Fejér-weight bound](https://www.erdosproblems.com/forum/thread/176?embed=1).
The linked Palomar entry checks the two cubic bounds, not these two answers as separate
declarations.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos176

/-- `APProp k ℓ N`: every `±1`-colouring `f` of `{1, …, N}` admits a `k`-term arithmetic
progression `a, a + d, …, a + (k-1) d` (with `d ≥ 1`) inside `{1, …, N}` whose signed sum
has absolute value at least `ℓ`. -/
def APProp (k : ℕ) (ℓ : ℝ) (N : ℕ) : Prop :=
  ∀ f : ℕ → ℤ, (∀ n, 1 ≤ n → n ≤ N → f n = 1 ∨ f n = -1) →
    ∃ a d : ℕ, 0 < d ∧ 1 ≤ a ∧ a + (k - 1) * d ≤ N ∧
      ℓ ≤ |((∑ i ∈ Finset.range k, f (a + i * d) : ℤ) : ℝ)|

/-- `N(k, ℓ)`: the least `N` with `APProp k ℓ N` (by convention `0` if no such `N` exists). -/
noncomputable def erdosN (k : ℕ) (ℓ : ℝ) : ℕ := sInf {N | APProp k ℓ N}

/-! ### The original questions -/

/-- Is it true that for every $c > 0$ there is $C > 1$ with $N(k, ck) \le C^k$ for all $k$?

For $c > 1$ no $N$ exists, so `erdosN` is `0` and the bound holds trivially. -/
@[category research open, AMS 5 11, question]
theorem erdos_176 :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, 1 < C ∧ ∀ k : ℕ, 1 ≤ k → (erdosN k (c * k) : ℝ) ≤ C ^ k := by
  sorry

/-- Is there $C > 1$ with $N(k, \sqrt{k}) \le C^k$ for all $k \ge 1$? -/
@[category research open, AMS 5 11, question]
theorem erdos_176.variants.sqrt :
    ∃ C : ℝ, 1 < C ∧ ∀ k : ℕ, 1 ≤ k → (erdosN k (√(k:ℝ)) : ℝ) ≤ C ^ k := by
  sorry

/-! ### Cubic bounds -/

/-- For $k \ge 2$, every $\pm 1$-colouring of $\{1, \dots, 50 k^3\}$ has a $k$-term arithmetic
progression with signed sum of absolute value at least $2$. -/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000047&version=1"]
theorem apProp_two (k : ℕ) (hk : 2 ≤ k) : APProp k 2 (50 * k ^ 3) := by
  sorry

/-- For $0 \le c < 1$ and $k \ge 1$, with $m = \lceil 2 / (1 - c^2) \rceil$, every
$\pm 1$-colouring of $\{1, \dots, 4 m^2 k^3\}$ has a $k$-term arithmetic progression with signed
sum of absolute value at least $c \sqrt{k}$. -/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000047&version=1"]
theorem apProp_sqrt (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) (k : ℕ) (hk : 1 ≤ k) :
    APProp k (c * √(k:ℝ)) (4 * ⌈2 / (1 - c ^ 2)⌉₊ ^ 2 * k ^ 3) := by
  sorry

end Erdos176
