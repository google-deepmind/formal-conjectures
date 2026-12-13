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
# Erdős Problem 861

*References:*
- [erdosproblems.com/861](https://www.erdosproblems.com/861)
- [A003022](https://oeis.org/A003022)
- [A143823](https://oeis.org/A143823)
- [A143824](https://oeis.org/A143824)
- [A227590](https://oeis.org/A227590)
- [Er92c] Erdős, P., *Some of my forgotten problems in number theory*. Hardy-Ramanujan J. (1992),
  34-50.
- [Gu04] Guy, Richard K., *Unsolved problems in number theory*. (2004), xviii+437.
- [KLRS15] Kohayakawa, Yoshiharu and Lee, Sang June and Rödl, Vojtěch and Samotij, Wojciech,
  *The number of Sidon sets and the maximum size of Sidon sets contained in a sparse random set of
  integers*. Random Structures Algorithms (2015), 1--25.
- [SaTh15] Saxton, David and Thomason, Andrew, *Hypergraph containers*. Invent. Math. (2015),
  925--992.

See also [30](https://www.erdosproblems.com/30) and [862](https://www.erdosproblems.com/862).
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace Erdos861

/-- Size of the largest Sidon subset of `{1, …, N}`. -/
noncomputable abbrev f (N : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/-- Number of Sidon subsets of `{1, …, N}`. -/
noncomputable abbrev Acount (N : ℕ) : ℕ := Finset.sidonSubsetCount (Finset.Icc 1 N)

/--
Let $f(N)$ be the size of the largest Sidon subset of $\{1,\ldots,N\}$ and $A(N)$ be the number of
Sidon subsets of $\{1,\ldots,N\}$. Is it true that
$$A(N)/2^{f(N)}\to \infty?$$

A problem of Cameron and Erdős. While $A(N)$ has not been completely determined, this question is
settled in the affirmative.
-/
@[category research solved, question, AMS 5 11]
theorem erdos_861.parts.i :
    Tendsto (fun N : ℕ ↦ (Acount N : ℝ) / (2 : ℝ) ^ f N) atTop atTop := by
  sorry

/--
Is it true that
$$A(N) = 2^{(1+o(1))f(N)}?$$

This is false: the lower bound $A(N)\ge 2^{(1.16+o(1)) f(N)}$ of Saxton and Thomason [SaTh15]
already prevents the exponent $1+o(1)$.
-/
@[category research solved, question, AMS 5 11]
theorem erdos_861.parts.ii :
    ¬ ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ N : ℕ in atTop, (Acount N : ℝ) = (2 : ℝ) ^ ((1 + o N) * f N) := by
  sorry

/-- It is known that $f(N)\sim N^{1/2}$. -/
@[category research solved, AMS 5 11]
theorem erdos_861.variants.f_sqrt :
    (fun N : ℕ ↦ (f N : ℝ)) ~[atTop] fun N : ℕ ↦ (N : ℝ).sqrt := by
  sorry

/--
The current best lower bound (for large $N$) is due to Saxton and Thomason [SaTh15]:
$$2^{(1.16+o(1)) f(N)}\leq A(N).$$
We state it with an explicit $\varepsilon$ (as in `erdos_862.variants.lower_bound`), since the
literature bound carries an $o(1)$ term in the exponent.
-/
@[category research solved, AMS 5 11]
theorem erdos_861.variants.lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (((1.16 : ℝ) - ε) * f N) ≤ Acount N := by
  sorry

/--
The current best upper bound (for large $N$) is due to Kohayakawa, Lee, Rödl, and Samotij
[KLRS15]:
$$A(N)\leq 2^{(c+o(1)) f(N)}, \qquad c = \log_2(32e) = 6.442\cdots.$$
The truncated constant $6.442$ is strictly smaller than $\log_2(32e)$, so we state the bound
with $\log_2(32e)+\varepsilon$ for every $\varepsilon>0$ rather than with $6.442$.
-/
@[category research solved, AMS 5 11]
theorem erdos_861.variants.upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (Acount N : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 (32 * Real.exp 1) + ε) * f N) := by
  sorry

/-- There is always at least one Sidon subset of `{1, …, N}` (the empty set). -/
@[category test, AMS 5 11]
theorem erdos_861.variants.one_le_Acount (N : ℕ) : 1 ≤ Acount N :=
  Finset.one_le_sidonSubsetCount _

/-- Trivial bound underlying the Cameron–Erdős ratio: `2^{f(N)} ≤ A(N)`. -/
@[category test, AMS 5 11]
theorem erdos_861.variants.two_pow_f_le_Acount (N : ℕ) : 2 ^ f N ≤ Acount N :=
  Finset.two_pow_maxSidonSubsetCard_le_sidonSubsetCount _

/-- Trivial size bound: `f(N) ≤ N`. -/
@[category test, AMS 5 11]
theorem erdos_861.variants.f_le_card (N : ℕ) : f N ≤ (Finset.Icc 1 N).card :=
  Finset.maxSidonSubsetCard_le_card _

/-- Trivial count bound: `A(N) ≤ 2^N` (actually `≤ 2^{#(Icc 1 N)}`). -/
@[category test, AMS 5 11]
theorem erdos_861.variants.Acount_le_two_pow (N : ℕ) :
    Acount N ≤ 2 ^ (Finset.Icc 1 N).card :=
  Finset.sidonSubsetCount_le_two_pow_card _

end Erdos861
