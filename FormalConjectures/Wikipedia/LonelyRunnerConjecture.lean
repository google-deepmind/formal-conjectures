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

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Lonely_runner_conjecture)
- T. Tao, *Some remarks on the lonely runner conjecture*, Contrib. Discrete Math. 13 (2018), 1–31.
- V. Bonfioli, *Lonely runner covering*, https://github.com/ElVec1o/lonely-runner-covering,
  doi:10.5281/zenodo.23435305 (v1.0.0, 2026) and doi:10.5281/zenodo.24088074 (v1.1.0, 2026).
- V. Bonfioli, *The lonely runner conjecture for eight and nine runners: a kernel-checked proof*,
  https://github.com/ElVec1o/lonely-runner-eight-and-nine-runners,
  doi:10.5281/zenodo.24359604 (2026) (formalizing Rosenfeld, arXiv:2509.14111 and arXiv:2512.01912,
  and Trakulthongchai, arXiv:2511.22427).
- Y. Zhang, *Tight instances of the lonely runner conjecture: one-entry modifications and the
  growth of speeds*, arXiv:2608.13599 (2026).
- D. H. Silver, *Unconditional computer-assisted proofs and Lean 4 verification of the lonely
  runner conjecture up to 18 runners*, https://github.com/silverdavi/lonely-runner,
  doi:10.5281/zenodo.24641893 (2026).
- T. Trakulthongchai, *Nine and ten lonely runners*, Electron. J. Combin. 33 (2) (2026), P2.46
  (preprint arXiv:2511.22427, 2025).
- D. H. Silver, *Subproblems, machinery, barriers, and new bounds across the lonely runner
  conjecture*, https://github.com/silverdavi/lonely-runner, doi:10.5281/zenodo.25420817 (2026).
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

/--
**Theorem 1.3 (Tao, 2017; arXiv:1701.02048).**
There exists an absolute constant $c > 0$ such that for all sufficiently large $n$,
the gap of loneliness satisfies
$\delta_n \ge \frac{1}{2n} + \frac{c \log n}{n^2 (\log \log n)^2}$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000047"]
theorem lonely_runner_conjecture.variants.tao_2017 :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        deltaGap n ≥
          ((1 : ℝ) / (2 * (n : ℝ))
            + c * Real.log (n : ℝ) /
                ((n : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2))) := by
  sorry

/-
## Solved finite runner counts and general-n families
-/

/--
**Up to five runners (`n ≤ 4` nonzero speeds; Betke–Wills 1972, Cusick 1973, Bienia et al. 1998).**
Proved unconditionally in Lean 4 (`SmallLRC.lean`, `LRC4.lean`; doi:10.5281/zenodo.24641893).
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000046"]
theorem lonely_runner_conjecture.variants.up_to_five_runners (n : ℕ) (hn : 1 ≤ n) (hle : n ≤ 4) :
    deltaGap n ≥ 1 / ((n : ℝ) + 1) := by
  sorry

/--
**Up to eighteen runners (`n ≤ 17` nonzero speeds; Silver 2026, doi:10.5281/zenodo.24641893).**
Unconditional Lean 4 proofs cover `1 ≤ n ≤ 7` in `silverdavi/lonely-runner` (`SmallLRC.lean`,
`LRC4.lean`–`LRC7.lean`) and `n = 7, 8` (eight and nine runners) in Bonfioli's formalization
(`ElVec1o/lonely-runner-eight-and-nine-runners`, doi:10.5281/zenodo.24359604, formalizing
Rosenfeld arXiv:2509.14111, Trakulthongchai arXiv:2511.22427, and Rosenfeld arXiv:2512.01912).
In `silverdavi/lonely-runner`, cases `8 ≤ n ≤ 17` are proved by a computer-assisted prime sieve
with forced divisors $D_{16} = 882{,}161{,}280$ and $D_{17} = 1{,}764{,}322{,}560$ and open
prime-gate certificates; the Lean 4 master theorems for `8 ≤ n ≤ 17` take those externally checked
certificates and geometry-of-numbers inputs as hypotheses.
-/
@[category research solved, AMS 5 11]
theorem lonely_runner_conjecture.variants.up_to_eighteen_runners
    (n : ℕ) (hn : 1 ≤ n) (hle : n ≤ 17) :
    deltaGap n ≥ 1 / ((n : ℝ) + 1) := by
  sorry

/--
**Up to ten runners (`n ≤ 9` nonzero speeds; Rosenfeld 2025 for `n = 7, 8`, Trakulthongchai 2025
for `n = 8, 9`).**
Proved unconditionally in the Lean 4 kernel across `1 ≤ n ≤ 9` (`LRC89`,
doi:10.5281/zenodo.25420817), with `n = 7, 8` also independently formalized in Lean 4 by Bonfioli
(`ElVec1o/lonely-runner-eight-and-nine-runners`, doi:10.5281/zenodo.24359604).
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000065&version=1"]
theorem lonely_runner_conjecture.variants.up_to_ten_runners
    (n : ℕ) (hn : 1 ≤ n) (hle : n ≤ 9) :
    deltaGap n ≥ 1 / ((n : ℝ) + 1) := by
  sorry

/--
**Prime-reflection bounded-speed theorem (Silver 2026, `BoundedLRC.lean`; special case `q = 2n + 1`
previously formalized in Lean 4 by Bonfioli 2026, doi:10.5281/zenodo.23435305, with a verified
`[1, 2n]` table for `2 ≤ n ≤ 126` in doi:10.5281/zenodo.24088074).**
Whenever $q$ is prime with $3n + 4 \le 2q$ and $q \le 2n + 1$, every $n$-tuple of distinct
velocities in $\{1, \dots, q - 1\}$ satisfies `deltaTuple v ≥ 1 / (n + 1)`. Combined with prime-gap
bounds, this proves the lonely runner conjecture whenever all speeds are at most $1.9 n$.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000046"]
theorem lonely_runner_conjecture.variants.prime_reflection {n q : ℕ} (hq : q.Prime)
    (hq_lo : 3 * n + 4 ≤ 2 * q) (hq_hi : q ≤ 2 * n + 1)
    (v : Fin n ↪ ℤ) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ (q : ℤ) - 1) :
    deltaTuple v ≥ 1 / ((n : ℝ) + 1) := by
  sorry

/--
**Bounded speeds `max v ≤ 1.9 n` (Silver 2026, doi:10.5281/zenodo.24641893).**
Every $n$-tuple ($n \ge 1$) of distinct positive integer velocities bounded by $1.9 n$ satisfies
`deltaTuple v ≥ 1 / (n + 1)`.
-/
@[category research solved, AMS 5 11]
theorem lonely_runner_conjecture.variants.bounded_one_point_nine {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n ↪ ℤ) (hpos : ∀ i, 0 < v i)
    (hbound : ∀ i, (v i : ℝ) ≤ (19 / 10 : ℝ) * (n : ℝ)) :
    deltaTuple v ≥ 1 / ((n : ℝ) + 1) := by
  sorry

/--
**Resolution of Zhang's Question 8.4 (arXiv:2608.13599; Silver 2026, `DeletionLRC.lean`).**
Does deleting speed $r \in \{1, \dots, n - 1\}$ from $\{1, \dots, n\}$ strictly raise the maximum
loneliness above $1 / n$ for every $n \ge 3$? Answered affirmatively and proved unconditionally in
Lean 4.
-/
@[category research solved, question, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000046"]
theorem lonely_runner_conjecture.variants.zhang_question_8_4 :
    ∀ n r : ℕ, 3 ≤ n → 1 ≤ r → r ≤ n - 1 →
      ∃ t : AddCircle (1 : ℝ), ∀ i ∈ (Finset.Icc 1 n).erase r,
        (1 : ℝ) / (n : ℝ) < dist ((i : ℤ) • t : AddCircle (1 : ℝ)) 0 := by
  sorry

/--
**Arbitrary two-entry modifications of `{1, ..., n}` (Silver 2026, doi:10.5281/zenodo.24641893).**
Every $n$-element set of positive integer velocities sharing at least $n - 2$ elements with
$\{1, \dots, n\}$ satisfies the lonely runner conjecture.
-/
@[category research solved, AMS 5 11]
theorem lonely_runner_conjecture.variants.two_entry_modifications {n : ℕ}
    (s : Finset ℕ) (hcard : s.card = n) (hpos : ∀ v ∈ s, 0 < v)
    (hinter : n - 2 ≤ (s ∩ Finset.Icc 1 n).card) :
    ∃ t : AddCircle (1 : ℝ), ∀ v ∈ s,
      1 / ((n : ℝ) + 1) ≤ dist ((v : ℤ) • t : AddCircle (1 : ℝ)) 0 := by
  sorry

/--
**Crossing the `2n` speed barrier when `2n + 3` is prime (Silver 2026,
doi:10.5281/zenodo.25305946).**
Whenever $n \ge 1$ and $2n + 3$ is prime, every $n$-tuple of distinct integer velocities in
$\{1, \dots, 2n + 2\}$ satisfies `deltaTuple v ≥ 1 / (n + 1)`.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000153&version=1"]
theorem lonely_runner_conjecture.variants.crossing_two_n_add_two {n : ℕ} (hn : 1 ≤ n)
    (hp : (2 * n + 3).Prime) (v : Fin n ↪ ℤ)
    (hv : ∀ i, 1 ≤ v i ∧ v i ≤ 2 * (n : ℤ) + 2) :
    deltaTuple v ≥ 1 / ((n : ℝ) + 1) := by
  sorry

/--
**Punctured triple-width box `[1, 3n + 2] \ {2n + 3}` when `2n + 3` is prime (Silver 2026,
doi:10.5281/zenodo.25305946).**
Whenever $n \ge 1$ and $2n + 3$ is prime, every $n$-tuple of distinct integer velocities in
$\{1, \dots, 3n + 2\} \setminus \{2n + 3\}$ satisfies `deltaTuple v ≥ 1 / (n + 1)`.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000153&version=1"]
theorem lonely_runner_conjecture.variants.punctured_triple_box {n : ℕ} (hn : 1 ≤ n)
    (hp : (2 * n + 3).Prime) (v : Fin n ↪ ℤ)
    (hv : ∀ i, 1 ≤ v i ∧ v i ≤ 3 * (n : ℤ) + 2 ∧ v i ≠ 2 * (n : ℤ) + 3) :
    deltaTuple v ≥ 1 / ((n : ℝ) + 1) := by
  sorry

/--
**Prime-offset bounded-speed window (Silver 2026, doi:10.5281/zenodo.25305946).**
Whenever $1 \le c \le (n + 1) / 3$ and $2(n + 1) + c$ is prime, every $n$-tuple of distinct
integer velocities in $\{1, \dots, 2(n + 1) - 2c + 2\}$ satisfies `deltaTuple v ≥ 1 / (n + 1)`.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000153&version=1"]
theorem lonely_runner_conjecture.variants.prime_offset {n c : ℕ} (hc1 : 1 ≤ c)
    (hc3 : 3 * c ≤ n + 1) (hp : (2 * (n + 1) + c).Prime) (v : Fin n ↪ ℤ)
    (hv : ∀ i, 1 ≤ v i ∧ v i ≤ 2 * (n : ℤ) + 4 - 2 * (c : ℤ)) :
    deltaTuple v ≥ 1 / ((n : ℝ) + 1) := by
  sorry

end LonelyRunnerConjecture
