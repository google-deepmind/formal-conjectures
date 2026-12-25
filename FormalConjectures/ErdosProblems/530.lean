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
# Erdős Problem 530

*References:*
- [erdosproblems.com/530](https://www.erdosproblems.com/530)
- [Ri69] Riddell, J., *On sets of numbers containing no $l$ terms in arithmetic progression*.
  Nieuw Arch. Wisk. (3) (1969), 204--209.
- [Er73] Erdős, P., *Problems and results on combinatorial number theory*. A survey of
  combinatorial theory (Proc. Internat. Sympos., Colorado State Univ., Fort Collins, Colo., 1971)
  (1973), 117--138.
- [KSS75] Komlós, J., Sulyok, M., and Szemerédi, E., *Linear problems in combinatorial number
  theory*. Acta Math. Acad. Sci. Hungar. (1975), 113--121.
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*. Ann. Discrete Math.
  (1980), 89--115.
- [AlEr85] Alon, N. and Erdős, P., *An application of graph theory to additive number theory*.
  European J. Combin. (1985), 201--203.
- [BaRi26] Bailleul, A. and Riblet, R., *On the largest Sidon subset in a finite subset of
  $\mathbb{R}^N$*. arXiv:2605.03181 (2026).
-/

@[expose] public section

open Filter
open scoped Asymptotics Topology

namespace Erdos530

/-- `HasSidonSubsetOfCard A k` holds if `A` contains a Sidon subset of cardinality `k`. -/
def HasSidonSubsetOfCard (A : Finset ℝ) (k : ℕ) : Prop :=
  ∃ S : Finset ℝ, S ⊆ A ∧ IsSidon (S : Set ℝ) ∧ S.card = k

/-- `UniformSidonSubsetSize N k` holds if every `N`-element subset `A ⊂ ℝ` contains a Sidon subset
of cardinality `k`. -/
def UniformSidonSubsetSize (N k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = N → HasSidonSubsetOfCard A k

/-- `ell N` ($\ell(N)$) is the largest $k \le N$ such that every $N$-element subset
$A \subset \mathbb{R}$ contains a Sidon subset of cardinality $k$. -/
noncomputable def ell (N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (UniformSidonSubsetSize N) N

/-- `HasSidonCoverOfCardAtMost A k` holds if `A` is the union of at most `k` Sidon subsets. -/
def HasSidonCoverOfCardAtMost (A : Finset ℝ) (k : ℕ) : Prop :=
  ∃ C : Finset (Finset ℝ),
    C.card ≤ k ∧ (∀ S ∈ C, S ⊆ A ∧ IsSidon (S : Set ℝ)) ∧ C.biUnion id = A

/-- `UniformSidonCoverBound N k` holds if every `N`-element subset `A ⊂ ℝ` can be covered by at
most `k` Sidon subsets. -/
def UniformSidonCoverBound (N k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = N → HasSidonCoverOfCardAtMost A k

/--
Let $\ell(N)$ be maximal such that every finite set $A \subset \mathbb{R}$ of size $N$ contains a
Sidon subset $S$ of size $\ell(N)$ (the only solutions to $a + b = c + d$ in $S$ are the trivial
ones). The order of growth is $\ell(N) \asymp N^{1/2}$: Erdős and Turán (1941) gives
$\ell(N) \le (1 + o(1))N^{1/2}$ via $\{1, \ldots, N\}$, and Komlós, Sulyok, and Szemerédi [KSS75]
proved $\ell(N) \gg N^{1/2}$.
-/
@[category research solved, AMS 5 11]
theorem erdos_530.parts.i :
    (fun N : ℕ ↦ (ell N : ℝ)) =Θ[atTop] (fun N : ℕ ↦ Real.sqrt N) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
In the strong-Sidon formulation (`IsSidon`, including repeated summands) recorded on
[erdosproblems.com/530](https://www.erdosproblems.com/530), is it true that
$\ell(N) \sim N^{1/2}$ (cf. [Ri69; Er80, p. 109])? Note that [Er73, p. 120, Eq. (1.3)] restricts
to distinct-summand pairs $j_1 < j_2$, whereas `ell` here uses `IsSidon`.

The answer for this strong-Sidon formulation is no: in fact
$\ell(N) < (1 - 2^{-1050004})\sqrt{N}$ for every $N \ge 2^{29400300}$.
-/
@[category research solved, question, AMS 5 11, formal_proof using lean4 at
  "https://github.com/shubhamphal/erdos-530/blob/42a01f6ba4fe9d8134a17976e3aaf5e70c28b0b6/Erdos530.lean#L3683"]
theorem erdos_530.parts.ii :
    ¬ ((fun N : ℕ ↦ (ell N : ℝ)) ~[atTop] (fun N : ℕ ↦ Real.sqrt N)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Quantitative strong-Sidon (`IsSidon`) upper bound giving `erdos_530.parts.ii`:
$\ell(N) < (1 - 2^{-1050004})\sqrt{N}$ for all $N \ge 2^{29400300}$.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://github.com/shubhamphal/erdos-530/blob/42a01f6ba4fe9d8134a17976e3aaf5e70c28b0b6/Erdos530.lean#L3646"]
theorem erdos_530.variants.upper_bound :
    ∀ N : ℕ, 2 ^ 29400300 ≤ N →
      (ell N : ℝ) < (1 - (2 : ℝ) ^ (-1050004 : ℤ)) * Real.sqrt N := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Strong-Sidon covering variant recorded on
[erdosproblems.com/530](https://www.erdosproblems.com/530): can every $N$-element subset of
$\mathbb{R}$ be covered by $(1 + o(1))N^{1/2}$ strong Sidon (`IsSidon`) subsets?

The answer for strong Sidon covers is no, by `erdos_530.variants.upper_bound` and pigeonhole.
The original question of Alon and Erdős [AlEr85, pp. 201, 203] asks for covers by weak Sidon
subsequences requiring distinct sums only over distinct pairs (e.g. $\{1, 2, 3\}$), which the
present strong-Sidon disproof leaves open.
-/
@[category research solved, question, AMS 5 11, formal_proof using lean4 at
  "https://github.com/shubhamphal/erdos-530/blob/42a01f6ba4fe9d8134a17976e3aaf5e70c28b0b6/Erdos530.lean#L3696"]
theorem erdos_530.variants.alon_erdos :
    ¬ ∃ K : ℕ → ℕ,
      (∀ N, UniformSidonCoverBound N (K N)) ∧
      ∀ ε > 0, ∀ᶠ N in atTop, (K N : ℝ) ≤ (1 + ε) * (N : ℝ).sqrt := by
  sorry

noncomputable def erdos_530.variants.limit_constant.answer : Option ℝ := sorry

/--
Determine the asymptotic constant $\lim_{N \to \infty} \ell(N) / N^{1/2}$ for the strong-Sidon
function `ell`, if the limit exists (cf. [Er73, p. 120; BaRi26]). Since existence of the limit is
also open, the answer is `some c` if $\ell(N) / N^{1/2} \to c$ and `none` if the limit does not
exist.
-/
@[category research open, question value, AMS 5 11]
theorem erdos_530.variants.limit_constant :
    ∀ c : ℝ,
      erdos_530.variants.limit_constant.answer = some c ↔
        Tendsto (fun N : ℕ ↦ (ell N : ℝ) / Real.sqrt N) atTop (nhds c) := by
  sorry

end Erdos530
