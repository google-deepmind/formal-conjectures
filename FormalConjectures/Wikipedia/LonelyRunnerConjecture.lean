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
# Lonely runner conjecture

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Lonely_runner_conjecture)
-/

@[expose] public section

namespace LonelyRunnerConjecture

/--
Consider $n$ runners on a circular track of unit length. At the initial time
$t = 0$, all runners are at the same position and start to run; the runners'
speeds are constant, all distinct, and may be negative. A runner is said to be
lonely at time $t$ if they are at a distance (measured along the circle) of at
least $\frac 1 n$ from every other runner. The lonely runner conjecture states that each
runner is lonely at some time, no matter the choice of speeds.
-/
@[category research open, AMS 11]
theorem lonely_runner_conjecture (n : ℕ)
    (speed : Fin n ↪ ℝ) (lonely : Fin n → ℝ → Prop)
    (lonely_def :
      ∀ r t, lonely r t ↔
        ∀ r2 : Fin n, r2 ≠ r →
        dist (t * speed r : UnitAddCircle) (t * speed r2) ≥ 1 / n)
    (r : Fin n) : ∃ t ≥ 0, lonely r t := by
  sorry

/-
## Variant: Tao (2017)
-/

/--
For an $n$-tuple of distinct integer velocities $v_1,\dots,v_n$,
`deltaTuple v` is the maximal value of $\min_i \|t v_i\|_{\mathbb{R}/\mathbb{Z}}$ over time.
-/
noncomputable def deltaTuple {n : ℕ} (v : Fin n → ℤ) : ℝ :=
  sSup { δ : ℝ | ∃ t : AddCircle (1 : ℝ), ∀ i : Fin n, δ ≤ dist (v i • t : AddCircle (1 : ℝ)) 0 }

/--
The $n$th *gap of loneliness* $\delta_n$: the infimum of `deltaTuple`
over all $n$-tuples of distinct nonzero integer velocities.
-/
noncomputable def deltaGap (n : ℕ) : ℝ :=
  sInf { d : ℝ | ∃ v : Fin n ↪ ℤ, (∀ i : Fin n, v i ≠ 0) ∧ d = deltaTuple v }

/-
## Solved cases: eight and nine runners
-/

/--
**Eight runners** ($7$ nonzero speeds). Proved by M. Rosenfeld, *The lonely runner conjecture
holds for eight runners*, arXiv:2509.14111 (2025).
Lean 4 formalization (standard axioms only):
https://github.com/ElVec1o/lonely-runner-eight-and-nine-runners,
doi:10.5281/zenodo.24359604, declaration
`LRSpectrumFull.EightRunnersReal.eight_runners_unconditional_real`
(stated for positive speeds; the bridge to `deltaGap` is not yet formalized).
-/
@[category research solved, AMS 11]
theorem lonely_runner_conjecture.variants.eight_runners :
    deltaGap 7 ≥ 1 / 8 := by
  sorry

/--
**Nine runners** ($8$ nonzero speeds). Proved by T. Trakulthongchai, *Nine and ten lonely
runners*, arXiv:2511.22427 (2025), and independently by M. Rosenfeld, *The lonely runner
conjecture holds for nine runners*, arXiv:2512.01912 (2025).
Lean 4 formalization (standard axioms only):
https://github.com/ElVec1o/lonely-runner-eight-and-nine-runners,
doi:10.5281/zenodo.24359604, declaration
`LRSpectrumFull.NineSound.Plan9.Assemble9Final.nine_runners_unconditional`
(stated for positive speeds; the bridge to `deltaGap` is not yet formalized).
-/
@[category research solved, AMS 11]
theorem lonely_runner_conjecture.variants.nine_runners :
    deltaGap 8 ≥ 1 / 9 := by
  sorry

/-
## Solved cases of the spectrum question

N. Kravitz, *Barely lonely runners and very lonely runners*, arXiv:1912.06034 (2019), conjectures
that for $n$ speeds `deltaTuple v` is either of the form $s/(ns+1)$ for a positive integer $s$, or
at least $1/n$.
-/

/--
**Four speeds.** The values of `deltaTuple` below $1/4$ on four distinct positive integer speeds
are exactly $j/(4j+2)$, $j \ge 2$, $j \ne 3$ (Yi, Gill and Bu, arXiv:2610.40694, Thm 1.2).
Lean 4 formalization: doi:10.5281/zenodo.24357909, declaration
`LRSpectrumFull.L4S5.four_speed_spectrum_iff`.
-/
@[category research solved, AMS 11]
theorem lonely_runner_conjecture.variants.four_speed_spectrum :
    {x : ℝ | ∃ v : Fin 4 ↪ ℤ, (∀ i, 0 < v i) ∧ deltaTuple v = x ∧ x < 1 / 4} =
      {x : ℝ | ∃ j : ℤ, 2 ≤ j ∧ j ≠ 3 ∧ x = (j : ℝ) / (4 * (j : ℝ) + 2)} := by
  sorry

/--
**Five speeds.** The values of `deltaTuple` below $1/5$ on five distinct positive integer speeds
are exactly $s/(5s+1)$, $s \ge 1$, each attained by $(1,2,3,4,5s)$ (value family due to Kravitz).
Lean 4 formalization: doi:10.5281/zenodo.24443755, declaration
`LRSpectrumFull.L5S5.five_speed_spectrum_iff_final`.
-/
@[category research solved, AMS 11]
theorem lonely_runner_conjecture.variants.five_speed_spectrum :
    {x : ℝ | ∃ v : Fin 5 ↪ ℤ, (∀ i, 0 < v i) ∧ deltaTuple v = x ∧ x < 1 / 5} =
      {x : ℝ | ∃ s : ℕ, 1 ≤ s ∧ x = (s : ℝ) / (5 * (s : ℝ) + 1)} := by
  sorry

/--
**Theorem 1.3 (Tao, 2017; arXiv:1701.02048).**
There exists an absolute constant $c > 0$ such that for all sufficiently large $n$,
the gap of loneliness satisfies
$\delta_n \ge \frac{1}{2n} + \frac{c \log n}{n^2 (\log \log n)^2}$.
-/
@[category research solved, AMS 11]
theorem lonely_runner_conjecture.variants.tao_2017 :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        deltaGap n ≥
          ((1 : ℝ) / (2 * (n : ℝ))
            + c * Real.log (n : ℝ) /
                ((n : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2))) := by
  sorry

end LonelyRunnerConjecture
