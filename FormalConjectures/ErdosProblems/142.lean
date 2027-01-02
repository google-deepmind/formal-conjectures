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
- [OAI26] OpenAI, *Quasipolynomial Bounds for Arithmetic Progressions* (2026).
  [Quantitative bound](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Model.lean#L31-L38)
  and [theorem](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean#L35-L36).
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
Show that $r_k(N) = o_k(N / \log N)$, where $r_k(N)$ is the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $k$-term arithmetic progression.

For $k = 2$, we have $r_2(N) = 1$ for $N \ge 1$. For fixed $k \ge 3$, the quantitative
bound in [OAI26] gives $r_k(N) \le C N \exp(-c(\log\log N)^{1+\eta})$ with
$C,c,\eta > 0$ depending only on $k$. Putting $t = \log\log N$, the ratio to $N/\log N$
is at most $C \exp(t-ct^{1+\eta})$, which tends to zero.
-/
@[category research solved, AMS 11]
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


-- TODO(firsching): at known upper bounds for small k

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

def erdos_142.variants.elementary.answer (k : ℕ) : Real.ExpLogExpr := sorry

/--
Proposed refinement of [Erdős Problem #142](https://www.erdosproblems.com/latex/142):
prove an elementary exponential-logarithmic asymptotic formula for $r_k(N)$ ($k \ge 3$),
imposing the additional condition relative to the original problem that the answer be
represented by an eventually well-defined syntactic expression in `Real.ExpLogExpr`
(ruling out both self-referential lookup functions such as $f_k(N) = r_k(N)$ and
oscillatory negative-base evaluations of `Real.rpow`).
-/
@[category research open, question value, AMS 11]
theorem erdos_142.variants.elementary (k : ℕ) (hk : 3 ≤ k) :
    (erdos_142.variants.elementary.answer k).EventuallyWellDefined ∧
      (fun N => (r k N : ℝ)) ~[atTop]
        (fun N => (erdos_142.variants.elementary.answer k).eval (N : ℝ)) := by
  sorry

def erdos_142.variants.elementary_isTheta.answer (k : ℕ) : Real.ExpLogExpr := sorry

/--
Proposed refinement of [Erdős Problem #142](https://www.erdosproblems.com/latex/142):
determine the order of magnitude of $r_k(N)$ ($k \ge 3$) via an eventually well-defined
elementary exponential-logarithmic expression in `Real.ExpLogExpr` (an extra syntactic
condition relative to the original problem).
-/
@[category research open, question value, AMS 11]
theorem erdos_142.variants.elementary_isTheta (k : ℕ) (hk : 3 ≤ k) :
    (erdos_142.variants.elementary_isTheta.answer k).EventuallyWellDefined ∧
      (fun N => (r k N : ℝ)) =Θ[atTop]
        (fun N => (erdos_142.variants.elementary_isTheta.answer k).eval (N : ℝ)) := by
  sorry

def erdos_142.variants.three_elementary.answer : Real.ExpLogExpr := sorry

/--
Proposed refinement of [Erdős Problem #142](https://www.erdosproblems.com/latex/142):
prove an elementary exponential-logarithmic asymptotic formula for $r_3(N)$ via an
eventually well-defined expression in `Real.ExpLogExpr` (an extra syntactic condition
relative to the original problem).
-/
@[category research open, question value, AMS 11]
theorem erdos_142.variants.three_elementary :
    erdos_142.variants.three_elementary.answer.EventuallyWellDefined ∧
      (fun N => (r 3 N : ℝ)) ~[atTop]
        (fun N => erdos_142.variants.three_elementary.answer.eval (N : ℝ)) := by
  sorry

/--
Sanity test: the Behrend shape $N \exp(-c (\log N)^{1/2})$ is expressible in `Real.ExpLogExpr`.
-/
@[category test, AMS 11]
theorem erdos_142.test_behrend_expressible (c : ℚ) (N : ℕ) :
    (Real.ExpLogExpr.subexpTemplate c (1 / 2)).eval (N : ℝ) =
      (N : ℝ) * Real.exp (-(c : ℝ) * (Real.log (N : ℝ)) ^ ((1 / 2 : ℚ) : ℝ)) := by
  simp

end Erdos142
