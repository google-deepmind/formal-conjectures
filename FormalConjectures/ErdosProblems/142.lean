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
# Erdős Problem 142

*References:*
- [erdosproblems.com/142](https://www.erdosproblems.com/142)
- [BS20] T. F. Bloom and O. Sisask, *Breaking the logarithmic barrier in Roth's theorem on
  arithmetic progressions*, [arXiv:2007.03528](https://arxiv.org/abs/2007.03528) (2020).
- [KM23] Z. Kelley and R. Meka, *Strong bounds for 3-progressions*,
  [arXiv:2302.05537](https://arxiv.org/abs/2302.05537) (2023).
- [BS23] T. F. Bloom and O. Sisask, *An improvement to the Kelley-Meka bounds on three-term
  arithmetic progressions*, [arXiv:2309.02353](https://arxiv.org/abs/2309.02353) (2023).
- [Le23] J. Leng, *Efficient Equidistribution of Nilsequences*,
  [arXiv:2312.10772](https://arxiv.org/abs/2312.10772) (2023).
- [Ra26] R. Raghavan, *Improved Bounds for 3-Progressions*,
  [arXiv:2603.27045](https://arxiv.org/abs/2603.27045) (2026).
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos142

noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry

/--
Prove an asymptotic formula for $r_k(N)$, the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $k$-term arithmetic progression.
That is, find $f_k$ with $r_k(N) / f_k(N) \to 1$ as $N \to \infty$.
-/
@[category research open, question value, AMS 11]
theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k := by
  sorry

/--
Show that $r_k(N) = o_k(N / \log N)$, where $r_k(N)$ the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $k$-term arithmetic progression.
-/
@[category research open, AMS 11]
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  sorry


def erdos_142.variants.isTheta.answer (k : ℕ) : ℕ → ℝ := sorry

/--
Determine the order of magnitude of $r_k(N)$, the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $k$-term arithmetic progression.
That is, find $f_k$ with $r_k(N) \asymp_k f_k(N)$.
-/
@[category research open, question value, AMS 11]
theorem erdos_142.variants.isTheta (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] erdos_142.variants.isTheta.answer k := by
  sorry


/--
The $k = 3$ case of `erdos_142.variants.lower`: $r_3(N) = o(N / \log N)$ as $N \to \infty$
(first proved by Bloom and Sisask [BS20] and sharpened to quasi-polynomial bounds in [KM23],
[BS23], [Ra26]; the $k = 4$ logarithmic threshold is also known via [Le23], while $k \ge 5$
remains open).
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000128&version=1"]
theorem erdos_142.variants.lower_three :
    (fun N : ℕ => (r 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by
  sorry

/--
Explicit quasi-polynomial upper bound with exponent $\gamma = 1/9$ for $3$-AP-free subsets
(Kelley–Meka / Bloom–Sisask framework [KM23], [BS23]): for all $N \ge 2$ with $r_3(N) > 0$,
$\log N \le 10^{40} (1 + \log((2N + 1) / r_3(N)))^9$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000128&version=1"]
theorem erdos_142.variants.kelley_meka_nine (N : ℕ) (hn : 2 ≤ N) (hr : 0 < r 3 N) :
    Real.log N ≤ 10 ^ 40 * (1 + Real.log (((2 * N + 1 : ℕ) : ℝ) / r 3 N)) ^ 9 := by
  sorry

/--
Quasi-polynomial upper bound with exponent $\gamma = 1/8$ for $3$-AP-free subsets ([KM23],
[BS23], [Ra26]): there exists $C > 0$ such that for all $N \ge 2$ with $r_3(N) > 0$,
$\log N \le C (1 + \log((2N + 1) / r_3(N)))^8$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000128&version=1"]
theorem erdos_142.variants.kelley_meka_eight :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → 0 < r 3 N →
      Real.log N ≤ C * (1 + Real.log (((2 * N + 1 : ℕ) : ℝ) / r 3 N)) ^ 8 := by
  sorry

/--
Quasi-polynomial upper bound with exponent $\gamma = 1/7$ for $3$-AP-free subsets (within the
Kelley–Meka / Bloom–Sisask framework [KM23], [BS23] with iterative re-sifting inspired by [Ra26]):
there exists $C > 0$ such that for all $N \ge 2$ with $r_3(N) > 0$,
$\log N \le C (1 + \log((2N + 1) / r_3(N)))^7$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000128&version=1"]
theorem erdos_142.variants.kelley_meka_seven :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → 0 < r 3 N →
      Real.log N ≤ C * (1 + Real.log (((2 * N + 1 : ℕ) : ℝ) / r 3 N)) ^ 7 := by
  sorry

-- TODO(firsching): add known upper bounds for small k >= 4

def erdos_142.variants.three.answer : ℕ → ℝ := sorry

/--
Prove an asymptotic formula for $r_3(N)$, the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $3$-term arithmetic progression.
That is, find $f$ with $r_3(N) / f(N) \to 1$ as $N \to \infty$.
-/
@[category research open, question value, AMS 11]
theorem erdos_142.variants.three : (fun N => (r 3 N : ℝ)) ~[atTop] erdos_142.variants.three.answer
    := by
  sorry

end Erdos142
