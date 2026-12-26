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
# Erdős Problem 1151

*References:*
- [erdosproblems.com/1151](https://www.erdosproblems.com/1151)
- [Va99] Various, *Some of Paul's favorite problems*. Booklet produced for the conference
  "Paul Erdős and his mathematics", Budapest, July 1999.
- [CL26] [*Chebyshev–Lagrange limit sets and the variants of an Erdős problem*](
  https://www.ulam.ai/research/erdos1151.pdf), 29 April 2026.
-/

@[expose] public section

open Filter

noncomputable section

namespace Erdos1151

/-- The $k$-th Chebyshev node in row $n$, indexed from zero. -/
def xNode (n k : ℕ) : ℝ :=
  Real.cos ((2 * k + 1) * Real.pi / (2 * n))

/-- The Lagrange interpolant at the $n$ roots of $T_n$, evaluated at $x$. -/
def chebLagEval (x : ℝ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (n : ℕ) : ℝ :=
  Polynomial.eval x (Lagrange.interpolate (Finset.range n) (xNode n)
    (fun k => f ⟨xNode n k, Real.cos_mem_Icc _⟩))

/-- The set of finite real cluster values of a sequence. -/
def clusterSet (u : ℕ → ℝ) : Set ℝ :=
  {y | MapClusterPt y atTop u}

/-- Finite real subsequential limits of the interpolants at $x$, starting with one node. -/
def clusterValues (x : ℝ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) : Set ℝ :=
  clusterSet (fun m => chebLagEval x f (m + 1))

/-- Every odd row has a node at zero. -/
@[category API, AMS 41]
theorem chebLagEval_zero_odd (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (m : ℕ) :
    chebLagEval 0 f (2 * m + 1) = f ⟨0, by norm_num⟩ := by
  have hinj : Set.InjOn (xNode (2 * m + 1)) (Finset.range (2 * m + 1)) :=
    Finset.nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_T_real_nodup _)
  have hzero : xNode (2 * m + 1) m = 0 := by
    unfold xNode
    convert Real.cos_pi_div_two using 2
    push_cast
    field_simp
  have h := Lagrange.eval_interpolate_at_node
    (fun k => f ⟨xNode (2 * m + 1) k, Real.cos_mem_Icc _⟩) hinj
    (show m ∈ Finset.range (2 * m + 1) from Finset.mem_range.mpr (by omega))
  simpa only [chebLagEval, hzero] using h

/--
Given $a_1,\ldots,a_n\in [-1,1]$ let
$$\mathcal{L}^nf(x) = \sum_{1\leq i\leq n}f(a_i)\ell_i(x)$$
be the unique polynomial of degree $n-1$ which agrees with $f$ on $a_i$ for $1\leq i\leq n$
(that is, the Lagrange interpolation polynomial).

Let $a_i$ be the set of Chebyshev nodes. Prove that, for any closed $A\subseteq [-1,1]$,
there exists a continuous function $f$ such that $A$ is the set of limit points of
$\mathcal{L}^nf(x)$.

We take $x$ fixed but arbitrary, as suggested on the problem page. This reading of [Va99]
is false for $x=0$ and $A=\varnothing$ since every odd row gives $f(0)$ [CL26, Lemma 6.3].
-/
@[category research solved, AMS 41]
theorem erdos_1151 :
    ¬ ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ A : Set ℝ, IsClosed A → A ⊆ Set.Icc (-1 : ℝ) 1 →
      ∃ f, clusterValues x f = A := by
  intro h
  obtain ⟨f, hf⟩ := h 0 (by norm_num) ∅ isClosed_empty (Set.empty_subset _)
  have hm : f ⟨0, by norm_num⟩ ∈ clusterValues 0 f := by
    apply MapClusterPt.of_comp (φ := fun m : ℕ => 2 * m)
      (tendsto_atTop_mono (fun m => show id m ≤ 2 * m by change m ≤ 2 * m; omega) tendsto_id)
    apply Tendsto.mapClusterPt
    simpa only [Function.comp_def, chebLagEval_zero_odd] using
      (tendsto_const_nhds (x := f ⟨0, by norm_num⟩) (f := (atTop : Filter ℕ)))
  simp [hf] at hm

/-- At a fixed $x$, a closed set $A$ occurs exactly when it is nonempty or
$x = \cos(\pi r)$ for a rational $r$ with odd reduced denominator [CL26, Theorem 1.1]. -/
@[category research open, AMS 41]
theorem erdos_1151.variants.classification (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (A : Set ℝ) (hA : IsClosed A) (hsub : A ⊆ Set.Icc (-1 : ℝ) 1) :
    (∃ f, clusterValues x f = A) ↔
      A.Nonempty ∨ ∃ r : ℚ, r ∈ Set.Icc 0 1 ∧ Odd r.den ∧ x = Real.cos (Real.pi * r) := by
  sorry

/-- If the set of points where the interpolants have a finite cluster value is closed,
it is the whole interval [CL26, Theorem 7.1]. -/
@[category research open, AMS 41]
theorem erdos_1151.variants.domain (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    IsClosed {x ∈ Set.Icc (-1 : ℝ) 1 | (clusterValues x f).Nonempty} →
      {x ∈ Set.Icc (-1 : ℝ) 1 | (clusterValues x f).Nonempty} = Set.Icc (-1 : ℝ) 1 := by
  sorry

/-- No single continuous function has cluster set $\{-1,1\}$ at every point of the
interval [CL26, Proposition 7.2]. -/
@[category research open, AMS 41]
theorem erdos_1151.variants.simultaneous :
    ¬ ∃ f, ∀ x ∈ Set.Icc (-1 : ℝ) 1, clusterValues x f = {-1, 1} := by
  sorry

end Erdos1151

end
