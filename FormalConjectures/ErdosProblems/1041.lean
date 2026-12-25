/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 1041

*Reference:* [erdosproblems.com/1041](https://www.erdosproblems.com/1041)
-/

@[expose] public section

open Polynomial MeasureTheory ENNReal Finset

namespace Erdos1041

section ComponentLemma

variable (n : ℕ) (f : ℂ[X]) (hn : n ≥ 2) (hnum : f.natDegree = n)
variable (h_monic : f.Monic)
variable (h : f.rootSet ℂ ⊆ Metric.ball 0 1)
include hn hnum h h_monic

/--
The length of a subset $s$ of $\mathbb{C}$ is defined to be its 1-dimensional
Hausdorff measure $\mathcal{H}^1(s)$.
-/
noncomputable def length (s : Set ℂ) : ℝ≥0∞ := μH[1] s

open scoped Classical in
/--
**Erdős–Herzog–Piranian Component Lemma** (Metric Properties of Polynomials, 1958):
If $f$ is a monic degree $n$ polynomial with all roots in the unit disk,
then some connected component
of $\{z \mid |f(z)| < 1\}$ contains at least two roots with multiplicity.

See p. 139, above Problem 5:
[EHP58] Erdős, P. and Herzog, F. and Piranian, G., _Metric properties of polynomials_.
  J. Analyse Math. (1958), 125-148.
-/
@[category research solved, AMS 32, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000001"]
theorem exists_connected_component_contains_two_roots :
    ∃ C, C ⊆ {z | ‖f.eval z‖ < 1} ∧ IsConnected C ∧
      2 ≤ (f.roots.filter (· ∈ C)).card := by
  sorry

end ComponentLemma

set_option linter.style.formal_proof_palomar false in
/--
Let
$$ f(z) = \prod_{i=1}^{n} (z - z_i) \in \mathbb{C}[x] $$
with $|z_i| < 1$ for all $i$.

Conjecture: Must there always exist a path of length less than 2 in
$$ \{ z \in \mathbb{C} \mid |f(z)| < 1 \} $$
which connects two of the roots of $f$?

The answer is negative. ani gave a counterexample of degree seven on the
[Erdős problems forum](https://www.erdosproblems.com/forum/thread/1041) on 7 September 2026.
The linked formalisation proves, for the member $s = 10^{-6}$ of ani's family, that every
connected subset of $\{ z \mid |f(z)| < 1 \}$ containing two distinct roots has
one-dimensional Hausdorff measure greater than $2$.
-/
@[category research solved, question, AMS 32, formal_proof using lean4 at
  "https://github.com/wcook04/plectis-erdos-lean/blob/587c48f213106c20ba2cdf3d585700c1394fc44f/verification/FC1041HausdorffCounterexample/lean/ErdosProblems/Erdos1041/Counterexample/HausdorffLength.lean#L449-L454"]
theorem erdos_1041 :
    ¬ ∀ (n : ℕ) (f : ℂ[X]), n ≥ 2 → f.natDegree = n → f.Monic →
      f.rootSet ℂ ⊆ Metric.ball 0 1 →
      ∃ (z₁ z₂ : ℂ) (h : ({z₁, z₂} : Multiset ℂ) ≤ f.roots) (γ : Path z₁ z₂),
        Set.range γ ⊆ { z : ℂ | ‖f.eval z‖ < 1 } ∧ length (Set.range γ) < 2 := by
  sorry

/-- Let $n\ge 2$ and $-1=y_0<y_1<\cdots<y_{n-1}=1$ be real roots.
There is an $i<n-1$ such that, for every $x\in[y_i,y_{i+1}]$,
$$
\left|\prod_{j=0}^{n-1}(x-y_j)\right|
\le \frac{1}{2^{n-1}\left(\cos\frac{\pi}{2n}\right)^n}.
$$
Here the formal statement uses $n=m+2$. This is Will Cook's
[quantitative whole-gap theorem](https://github.com/wcook04/plectis-erdos/blob/a14777b3219873bc8343205cca0bb3bb6530e8fa/paper/1041/erdos1041-lemniscate-reasoning-surface.tex#L1745-L1832).
[Erdős, Herzog and Piranian (1958)](https://users.renyi.hu/~p_erdos/1958-05.pdf)
proved a qualitative collinear result; the sharp constant comes from the
classical Chebyshev extremal configuration. This is the affine-normalized
collinear core: the endpoints `-1` and `1` lie on the unit-circle boundary.
Scaling a real root set of diameter less than `2` gives the strict-disc
collinear consequence. The parent `erdos_1041` is the settled negative path
assertion. -/
@[category research solved, AMS 32, formal_proof using lean4 at
  "https://github.com/wcook04/plectis-erdos-lean/blob/45bcf390b6e027ecea1214e774e484095c213305/verification/FC1041SharpGapCurrent/FC6576Solution.lean#L5-L12"]
theorem erdos_1041.variants.sharp_collinear_gap {m : ℕ} (Y : Fin (m + 2) → ℝ)
    (hY : StrictMono Y) (hY0 : Y 0 = -1)
    (hY1 : Y (Fin.last (m + 1)) = 1) :
    ∃ i : Fin (m + 1), ∀ x ∈ Set.Icc (Y i.castSucc) (Y i.succ),
      |∏ j, (x - Y j)| ≤
        1 / (2 ^ ((m + 2) - 1) *
          Real.cos (Real.pi / (2 * (((m + 2 : ℕ) : ℝ)))) ^ (m + 2)) := by
  sorry

end Erdos1041
