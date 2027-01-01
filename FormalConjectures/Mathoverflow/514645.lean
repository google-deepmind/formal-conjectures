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
# Mathoverflow 514645: Local maximality of odd regular polygons for products of distances

For a labelled configuration of $n$ planar points with pairwise distances at most $2$, let
$\Delta(r)=\prod_{i<j}|r_i-r_j|^2$. For odd $n$, the regular $n$-gon of diameter $2$ is
conjectured to maximize $\Delta$ globally; see Erdős Problem 1045. This file records the distinct
questions of strict local maximality and quadratic stability modulo Euclidean isometries.

*References:*
- [mathoverflow/514645](https://mathoverflow.net/questions/514645).
- Asked by [*Abhimaan S Nair*](https://mathoverflow.net/users/598138/abhimaan-s-nair).
- [EHP58] P. Erdős, F. Herzog and G. Piranian, *Metric properties of polynomials*,
  J. Analyse Math. 6 (1958), 125–148.
- [CDDHT26] S. Cambie, A. Decadt, Y. Dong, T. Hu and Q. Tang, *On the maximum product of distances
  of diameter $2$ point sets*, [arXiv:2603.07088](https://arxiv.org/abs/2603.07088) (2026).
-/

@[expose] public section

namespace Mathoverflow514645

/-- The product $\Delta(r)=\prod_{i<j}|r_i-r_j|^2$. -/
noncomputable def delta {n : ℕ} (r : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ‖r i - r j‖ ^ 2

/-- All pairwise distances are at most $2$. -/
def Feasible {n : ℕ} (r : Fin n → ℂ) : Prop :=
  ∀ i j, ‖r i - r j‖ ≤ 2

/-- The regular $n$-gon of diameter $2$, for odd $n\ge3$. Its circumradius is
$1/\cos(\pi/(2n))$. -/
noncomputable def regular (n : ℕ) (k : Fin n) : ℂ :=
  ((1 / Real.cos (Real.pi / (2 * n)) : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (k : ℕ) / n : ℝ) : ℂ) * Complex.I)

/-- The orbit of the regular polygon under all Euclidean isometries of the plane, including
reflections. -/
def orbit (n : ℕ) : Set (Fin n → ℂ) :=
  {s | ∃ f : ℂ ≃ᵃⁱ[ℝ] ℂ, ∀ k, s k = f (regular n k)}

/-- The Euclidean distance between two labelled configurations in the plane. -/
noncomputable def configDist {n : ℕ} (r s : Fin n → ℂ) : ℝ :=
  Real.sqrt (∑ k, ‖r k - s k‖ ^ 2)

/-- The Euclidean distance from a configuration to the orbit of the regular polygon. -/
noncomputable def orbitDist (n : ℕ) (r : Fin n → ℂ) : ℝ :=
  sInf (configDist r '' orbit n)

/-- For every odd $n\ge5$, is the regular $n$-gon of diameter $2$ a strict local maximizer of
$\Delta$ among feasible configurations, modulo Euclidean isometries? -/
@[category research open, question, AMS 30 52]
theorem mathoverflow_514645 :
    ∀ n : ℕ, 5 ≤ n → Odd n →
      ∃ ε : ℝ, 0 < ε ∧ ∀ r : Fin n → ℂ, Feasible r →
        configDist r (regular n) < ε → r ∉ orbit n →
          delta r < delta (regular n) := by
  sorry

/-- For every odd $n\ge5$, does the regular $n$-gon satisfy quantitative quadratic stability:
$\log\Delta(r^\circ)-\log\Delta(r)\ge c_n\operatorname{dist}(r,O_n)^2$ for some $c_n>0$ and all
sufficiently close feasible configurations $r$, with the same value of $\Delta$ locally only on
the orbit? -/
@[category research open, question, AMS 30 52]
theorem mathoverflow_514645.variants.quadratic_stability :
    ∀ n : ℕ, 5 ≤ n → Odd n →
      ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ r : Fin n → ℂ, Feasible r →
        configDist r (regular n) < ε →
          0 < delta r ∧
          c * orbitDist n r ^ 2 ≤ Real.log (delta (regular n)) - Real.log (delta r) ∧
          (delta r = delta (regular n) ↔ r ∈ orbit n) := by
  sorry

end Mathoverflow514645
