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
# Green's Open Problem 9

References:
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.9)
- [BlSi20] Bloom, Thomas F., and Olof Sisask. "Breaking the logarithmic barrier in Roth's theorem on
  arithmetic progressions." arXiv preprint arXiv:2007.03528 (2020).
- [OAI26] OpenAI, *Quasipolynomial Bounds for Arithmetic Progressions*. OpenAI Math Release
  preprint (2026).
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf
-/

@[expose] public section

open Filter

namespace Green9

/--
The quantity $r_k(N)$, defined as the size of the largest subset of $\{1, \dots, N\}$ without
non-trivial $k$-term arithmetic progressions.
-/
noncomputable def r (k N : ℕ) : ℕ := (Finset.Icc 1 N).maxAPFreeCard k

/--
Problem 9 (i): is $r_3(N) \ll N(\log N)^{-10}$?

Solved in [BlSi20].
-/
@[category research solved, AMS 5]
theorem green_9_i :
    (fun (N : ℕ) ↦ (r 3 N : ℝ)) ≪ fun (N : ℕ) ↦ (N : ℝ) * (Real.log N) ^ (-10 : ℝ) := by
  sorry

/--
Problem 9 (ii): is $r_5(N) \ll N(\log N)^{-c}$?

OpenAI [OAI26, Theorem 1.1] gives a positive answer in an unrefereed preprint: for each $k \ge 3$
there are constants $C_k, c_k, \varepsilon_k > 0$ with
$r_k(N) \le C_k N \exp(-c_k (\log N)^{\varepsilon_k})$ for all $N \ge 2$. For $k = 5$ this is
$\ll N(\log N)^{-c}$ for every $c > 0$. OpenAI's Lean library proves a weaker bound
(`OAI.Erdos3.manuscriptQuantitativeDensityTheorem`): for each $k \ge 3$ there are constants
$C, c, \eta > 0$ with $r_k(N) \le C N \exp(-c (\log \log N)^{1+\eta})$ for all $N \ge 3$. Since
$(\log \log N)^{\eta} \to \infty$, this still gives $r_5(N) \ll N(\log N)^{-c}$ for every $c > 0$.
The Lean proof has no Palomar entry yet.
-/
@[category research open, question, AMS 5]
theorem green_9_ii :
    ∃ c > (0 : ℝ), (fun (N : ℕ) ↦ (r 5 N : ℝ))
      ≪ fun (N : ℕ) ↦ (N : ℝ) * (Real.log N) ^ (-c) := by
  sorry

/--
Problem 9 (iii): is $r_4(\mathbf{F}_5^n) \ll N^{1-c}$, where $N=5^n$?
-/
@[category research open, question, AMS 5]
theorem green_9_iii :
    ∃ c > (0 : ℝ), (fun (n : ℕ) ↦ ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 : ℝ))
      ≪ fun (n : ℕ) ↦ ((5 : ℝ) ^ n) ^ (1 - c) := by
  sorry

-- TODO(jeangud): Add some additional bounds from the literature.

end Green9
