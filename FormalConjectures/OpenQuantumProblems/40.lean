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
# Open Quantum Problem 40: Refinement of the Bessis–Moussa–Villani conjecture

For positive semidefinite matrices $A, B$ and $n, m \ge 0$, let $\binom{n+m}{n} p_{nm}(A, B)$ be
the coefficient of $t^n s^m$ in $\operatorname{tr}(tA + sB)^{n+m}$. Equivalently, $p_{nm}(A, B)$ is
the average of $\operatorname{tr} W$ over all words $W$ with $n$ letters $A$ and $m$ letters $B$.
The problem, due to D. Hägele, asks to show
$$\operatorname{tr}(A^n B^m) \ge p_{nm}(A, B) \ge \operatorname{tr} \exp(n \log A + m \log B).$$

The upper bound is false: Cha and Lee [CL26] give $3 \times 3$ counterexamples for all
$n, m \ge 5$. The lower bound holds: it is proved in an AI-written preprint [Sa26], which is not
peer reviewed, and a formal proof is linked from `refined_bmv.parts.lower`. For $n = m = 1$ it is
the Golden–Thompson inequality [Go65, Th65], stated as `refined_bmv.variants.golden_thompson`.

Lieb and Seiringer [LS04] showed that the Bessis–Moussa–Villani conjecture [BMV75] is equivalent
to $p_{nm}(A, B) \ge 0$ for all positive semidefinite $A, B$. Stahl [St13] proved it.

*References:*
- Open Quantum Problems, Problem 40:
  <https://oqp.iqoqi.oeaw.ac.at/refinement-of-the-bessis-moussa-villani-conjecture>
- Formal Conjectures issue #3457:
  <https://github.com/google-deepmind/formal-conjectures/issues/3457>
- [BMV75] D. Bessis, P. Moussa and M. Villani, *Monotonic converging variational approximations to
  the functional integrals in quantum statistical mechanics*, J. Math. Phys. 16, 2318–2325 (1975),
  [DOI](https://doi.org/10.1063/1.522463).
- [CL26] H. Cha and J. Lee, *One-parameter counterexamples to the refined Bessis-Moussa-Villani
  conjecture*, [arXiv:2603.19927](https://arxiv.org/abs/2603.19927) (2026).
- [Go65] S. Golden, *Lower bounds for the Helmholtz function*, Phys. Rev. 137, B1127–B1128 (1965),
  [DOI](https://doi.org/10.1103/PhysRev.137.B1127).
- [LS04] E. H. Lieb and R. Seiringer, *Equivalent forms of the Bessis–Moussa–Villani conjecture*,
  J. Stat. Phys. 115, 185–190 (2004),
  [DOI](https://doi.org/10.1023/B:JOSS.0000019811.15510.27).
- [Sa26] Saturnboots (GitHub account), *The lower bound in the refined Bessis–Moussa–Villani
  conjecture*, preprint (2026),
  [PDF](https://github.com/Saturnboots/quantum-research-notes/blob/7c093134d02286a9259ee4ffac502f908efd7479/M14-refined-bmv/paper.pdf).
- [St13] H. R. Stahl, *Proof of the BMV conjecture*, Acta Math. 211, 255–290 (2013),
  [DOI](https://doi.org/10.1007/s11511-013-0104-z).
- [Th65] C. J. Thompson, *Inequality with applications in statistical mechanics*,
  J. Math. Phys. 6, 1812–1813 (1965), [DOI](https://doi.org/10.1063/1.1704727).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem40

variable {d : ℕ}

/-- The sum of $\operatorname{tr} W$ over all words $W$ with $n$ letters $A$ and $m$ letters $B$.
A word is a map `w : Fin (n + m) → Bool` with exactly $n$ values `true`, where `true` stands for
$A$. This sum is the coefficient of $t^n s^m$ in $\operatorname{tr}(tA + sB)^{n+m}$. -/
noncomputable def wordTraceSum (A B : Matrix (Fin d) (Fin d) ℂ) (n m : ℕ) : ℂ :=
  ∑ w ∈ Finset.univ.filter
      (fun w : Fin (n + m) → Bool => (Finset.univ.filter (w · = true)).card = n),
    (List.ofFn fun i => if w i then A else B).prod.trace

/-- The average $p_{nm}(A, B)$ of $\operatorname{tr} W$ over all $\binom{n+m}{n}$ words $W$ with
$n$ letters $A$ and $m$ letters $B$. -/
noncomputable def wordTraceAverage (A B : Matrix (Fin d) (Fin d) ℂ) (n m : ℕ) : ℂ :=
  wordTraceSum A B n m / (n + m).choose n

/-- The empty word gives $\operatorname{tr} 1 = d$. -/
@[category test, AMS 15]
theorem wordTraceSum_zero_zero (A B : Matrix (Fin d) (Fin d) ℂ) : wordTraceSum A B 0 0 = d := by
  simp [wordTraceSum]

/-- $p_{11}(A, B) = \operatorname{tr}(AB)$, since $\operatorname{tr}(BA) = \operatorname{tr}(AB)$. -/
@[category test, AMS 15]
theorem wordTraceAverage_one_one (A B : Matrix (Fin d) (Fin d) ℂ) :
    wordTraceAverage A B 1 1 = (A * B).trace := by
  have h : Finset.univ.filter (fun w : Fin (1 + 1) → Bool =>
      (Finset.univ.filter (w · = true)).card = 1) = {![true, false], ![false, true]} := by
    decide
  rw [wordTraceAverage, wordTraceSum, h, Finset.sum_pair (by decide)]
  simp [Matrix.trace_mul_comm B A]

/--
**Open Quantum Problem 40, upper bound.** Is $\operatorname{tr}(A^n B^m) \ge p_{nm}(A, B)$ for all
positive semidefinite $A, B$ and $n, m \ge 0$?

No. Cha and Lee [CL26, Corollary 2] give $3 \times 3$ positive semidefinite matrices $A_x, B_x$ with
$p_{nm}(A_x, B_x) / \operatorname{tr}(A_x^n B_x^m) \to \infty$ as $x \to 0$, for all $n, m \ge 5$.
Both sides are real, so we compare real parts.
-/
@[category research solved, question, AMS 15 47 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000009&version=1"]
theorem refined_bmv.parts.upper :
    ¬ ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.PosSemidef → B.PosSemidef → ∀ n m : ℕ,
      (wordTraceAverage A B n m).re ≤ (A ^ n * B ^ m).trace.re := by
  sorry

/--
**Open Quantum Problem 40, lower bound.** Is
$p_{nm}(A, B) \ge \operatorname{tr} \exp(n \log A + m \log B)$ for all positive definite $A, B$
and $n, m \ge 0$?

The problem page states the conjecture for positive semidefinite matrices. We take $A, B$ positive
definite, so that $\log A$ and $\log B$ are defined. Both sides are real, so we compare real parts.

Yes. The preprint [Sa26] proves it for all positive $n, m$ and every dimension. The linked formal
proof follows its argument, with a different positive measure in one step.
-/
@[category research solved, question, AMS 15 47 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000084&version=1"]
theorem refined_bmv.parts.lower :
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.PosDef → B.PosDef → ∀ n m : ℕ,
      (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
        (wordTraceAverage A B n m).re := by
  sorry

/--
The case $n = m = 1$ of the lower bound is the Golden–Thompson inequality
$\operatorname{tr} \exp(\log A + \log B) \le \operatorname{tr}(AB)$ [Go65, Th65].
-/
@[category research solved, AMS 15 47 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000018&version=1"]
theorem refined_bmv.variants.golden_thompson :
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.PosDef → B.PosDef →
      (cfc Real.exp (cfc Real.log A + cfc Real.log B)).trace.re ≤ (A * B).trace.re := by
  sorry

end OpenQuantumProblem40
