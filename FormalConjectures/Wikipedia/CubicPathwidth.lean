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
# Pathwidth of cubic graphs

A path decomposition of a graph $G$ is a sequence of bags $X_0, \dots, X_{m-1}$ of vertices. Every
vertex and every edge lies in some bag, and the bags that contain a given vertex are consecutive.
Its width is the largest bag size minus $1$. The pathwidth of $G$ is the least width of a path
decomposition.

Every $n$-vertex graph of maximum degree at most $3$ has pathwidth at most $n/6 + o(n)$, and some
cubic graphs have pathwidth at least $0.082n$ [FH06]. The upper bound was improved to
$c_3 n + o(n)$ with $c_3 = \frac{3}{4\pi}\arccos\frac{5}{6} \approx 0.1398$ [Ga26]. What is the
largest possible pathwidth of an $n$-vertex cubic graph?

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Pathwidth)
- [FH06] Fomin, F. V. and Høie, K., *Pathwidth of cubic graphs and exact algorithms*.
  Inform. Process. Lett. 97 (2006), 191-196.
- [Ga26] Gaspers, S., *Path decompositions of sparse graphs via Gaussian sweeps and faster
  exponential algorithms*. [arXiv:2611.05146](https://arxiv.org/abs/2611.05146) (2026).
-/

@[expose] public section

open Filter SimpleGraph

namespace CubicPathwidth

variable {V : Type*} [Fintype V]

/-- `G` has a path decomposition of width at most `k`: bags `X 0, ..., X (m - 1)` of size at most
`k + 1` such that every vertex and every edge lies in some bag, and the bags that contain a given
vertex are consecutive. -/
def PathwidthLE (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (X : Fin m → Finset V), (∀ v, ∃ i, v ∈ X i) ∧
    (∀ v w, G.Adj v w → ∃ i, v ∈ X i ∧ w ∈ X i) ∧
    (∀ v (i j l : Fin m), i ≤ j → j ≤ l → v ∈ X i → v ∈ X l → v ∈ X j) ∧
    ∀ i, (X i).card ≤ k + 1

/-- The pathwidth of `G`. -/
noncomputable def pathwidth (G : SimpleGraph V) : ℕ :=
  sInf {k | PathwidthLE G k}

/-- Sanity check: one bag with every vertex is a path decomposition. -/
@[category test, AMS 5]
theorem pathwidthLE_card (G : SimpleGraph V) : PathwidthLE G (Fintype.card V) :=
  ⟨1, fun _ ↦ Finset.univ, fun _ ↦ ⟨0, Finset.mem_univ _⟩,
    fun _ _ _ ↦ ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩, fun _ _ _ _ _ _ _ _ ↦ Finset.mem_univ _,
    fun _ ↦ by simp⟩

/-- The largest pathwidth of a cubic graph on `n` vertices, or `0` if there is none. -/
noncomputable def maxCubicPathwidth (n : ℕ) : ℕ :=
  sSup {k | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsRegularOfDegree 3 ∧
    pathwidth G = k}

/-- The asymptotic constant in the largest pathwidth of an $n$-vertex cubic graph. -/
noncomputable def cubic_pathwidth.answer : ℝ := sorry

/--
What is the largest possible pathwidth of an $n$-vertex cubic graph? We ask for the constant
$c = \limsup_{n \to \infty} p(n)/n$, where $p(n)$ is the largest pathwidth of a cubic graph on
$n$ vertices. It is known that $0.082 \le c \le \frac{3}{4\pi}\arccos\frac{5}{6}$ [FH06], [Ga26].
-/
@[category research open, question value, AMS 5]
theorem cubic_pathwidth :
    limsup (fun n : ℕ ↦ (maxCubicPathwidth n : ℝ) / n) atTop = cubic_pathwidth.answer := by
  sorry

/--
Every graph on $n$ vertices with maximum degree at most $3$ has pathwidth at most
$n/6 + o(n)$ [FH06].
-/
@[category research solved, AMS 5]
theorem cubic_pathwidth.variants.upper_bound :
    ∃ f : ℕ → ℝ, f =o[atTop] (fun n ↦ (n : ℝ)) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (∀ v, G.degree v ≤ 3) →
        (pathwidth G : ℝ) ≤ n / 6 + f n := by
  sorry

/--
Every graph on $n$ vertices with maximum degree at most $3$ has pathwidth at most
$c_3 n + o(n)$, where $c_3 = \frac{3}{4\pi}\arccos\frac{5}{6} \approx 0.1398$ [Ga26].
-/
@[category research solved, AMS 5]
theorem cubic_pathwidth.variants.gaussian_sweep :
    ∃ f : ℕ → ℝ, f =o[atTop] (fun n ↦ (n : ℝ)) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (∀ v, G.degree v ≤ 3) →
        (pathwidth G : ℝ) ≤ 3 / (4 * Real.pi) * Real.arccos (5 / 6) * n + f n := by
  sorry

/--
For infinitely many $n$ there is a cubic graph on $n$ vertices with pathwidth at least
$0.082n$ [FH06].
-/
@[category research solved, AMS 5]
theorem cubic_pathwidth.variants.lower_bound :
    ∃ᶠ n : ℕ in atTop, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ (0.082 : ℝ) * n ≤ pathwidth G := by
  sorry

end CubicPathwidth
