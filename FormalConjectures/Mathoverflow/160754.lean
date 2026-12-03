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
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# MathOverflow 160754

*Reference:* [mathoverflow/160754](https://mathoverflow.net/questions/160754)
Asked by **Juan-Carlos Álvarez Paiva**
([`alvarezpaiva`](https://mathoverflow.net/users/21123/alvarezpaiva)) on March 18, 2014
(edited March 19, 2014): *"An affine invariant of convex bodies"*.

For a compact convex body $K \subset \mathbb{R}^n$ containing the origin in its interior and
$\lambda \ge 1$, define the $\lambda$-almost-symmetry shell
$\mathcal{R}((K, 0), \lambda) = \{A \in \mathrm{GL}(n, \mathbb{R}) :
\lambda^{-1} K \subseteq A(K) \subseteq \lambda K\}$ and its $\mathrm{GL}(n, \mathbb{R})$ Haar
measure $\rho((K, 0), \lambda) = \int_{\mathcal{R}((K, 0), \lambda)} |\det A|^{-n}\,dA$. Question 3
asks whether origin-centered ellipsoids maximize $\rho((K, 0), \lambda)$, at least in dimension
$n = 2$.

This module records the affirmative answer in dimension $n = 2$ (by $\mathrm{GL}(2, \mathbb{R})$
invariance, every origin-centered ellipse has the same value of $\rho$ as the closed Euclidean unit
disk), together with its sharp orientation-preserving and orientation-reversing refinements, the
exact closed-form Haar measure on the unit disk, and two standalone sharp inequalities proved along
the way (a two-dimensional de Sitter slab inequality and a $\pi$-periodic circle-cotangent
inequality). Higher dimensions $n \ge 3$ of Question 3 and Questions 1, 2, 4, 5, and 6 of the post
remain open.
-/

@[expose] public section

namespace Mathoverflow160754

open MeasureTheory Set Real
open scoped Pointwise ENNReal

/-- The closed Euclidean unit disk in $\mathbb{R}^2$. -/
def disk : Set (Fin 2 → ℝ) :=
  {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}

/-- The $\lambda$-almost-symmetry shell $\mathcal{R}(K, \lambda)$ of matrices $A$ with
$\lambda^{-1} K \subseteq A(K) \subseteq \lambda K$ (when $0 \in \mathrm{int}(K)$ and
$\lambda \ge 1$, the lower inclusion forces $\det A \ne 0$). -/
def Rset (K : Set (Fin 2 → ℝ)) (lam : ℝ) : Set (Fin 2 → Fin 2 → ℝ) :=
  {A | lam⁻¹ • K ⊆ (fun x => (Matrix.of A).mulVec x) '' K ∧
    (fun x => (Matrix.of A).mulVec x) '' K ⊆ lam • K}

/-- The $\mathrm{GL}(2, \mathbb{R})$ Haar measure
$\rho(K, \lambda) = \int^{-}_{\mathcal{R}(K, \lambda)} |\det A|^{-2}\,dA$. -/
noncomputable def rho (K : Set (Fin 2 → ℝ)) (lam : ℝ) : ℝ≥0∞ :=
  ∫⁻ A in Rset K lam, ENNReal.ofReal (|(Matrix.of A).det| ^ 2)⁻¹

/-- The orientation-preserving component $\mathcal{R}^{+}(K, \lambda)$. -/
def RsetPos (K : Set (Fin 2 → ℝ)) (lam : ℝ) : Set (Fin 2 → Fin 2 → ℝ) :=
  {A ∈ Rset K lam | 0 < (Matrix.of A).det}

/-- The orientation-reversing component $\mathcal{R}^{-}(K, \lambda)$. -/
def RsetNeg (K : Set (Fin 2 → ℝ)) (lam : ℝ) : Set (Fin 2 → Fin 2 → ℝ) :=
  {A ∈ Rset K lam | (Matrix.of A).det < 0}

/-- The $\mathrm{GL}^{+}(2, \mathbb{R})$ Haar measure $\rho^{+}(K, \lambda)$. -/
noncomputable def rhoPos (K : Set (Fin 2 → ℝ)) (lam : ℝ) : ℝ≥0∞ :=
  ∫⁻ A in RsetPos K lam, ENNReal.ofReal (|(Matrix.of A).det| ^ 2)⁻¹

/-- The $\mathrm{GL}^{-}(2, \mathbb{R})$ Haar measure $\rho^{-}(K, \lambda)$. -/
noncomputable def rhoNeg (K : Set (Fin 2 → ℝ)) (lam : ℝ) : ℝ≥0∞ :=
  ∫⁻ A in RsetNeg K lam, ENNReal.ofReal (|(Matrix.of A).det| ^ 2)⁻¹

/-- Area-preserving cylindrical parameterization
$(\varphi, z) \mapsto (\sqrt{1 + z^2}\cos\varphi, \sqrt{1 + z^2}\sin\varphi, z)$ of the
two-dimensional de Sitter hyperboloid $\mathrm{dS}^2 \subset \mathbb{R}^{2,1}$. -/
noncomputable def dsCyl (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (√(1 + p.2 ^ 2) * Real.cos p.1, √(1 + p.2 ^ 2) * Real.sin p.1, p.2)

/-- The Minkowski bilinear form $w_1 w_1' + w_2 w_2' - w_3 w_3'$ on $\mathbb{R}^{2,1}$. -/
def lorentzIP (w w' : ℝ × ℝ × ℝ) : ℝ :=
  w.1 * w'.1 + w.2.1 * w'.2.1 - w.2.2 * w'.2.2

set_option linter.style.formal_proof_palomar false in
/--
Does the closed Euclidean unit disk (and hence every origin-centered ellipse) maximize the
$\mathrm{GL}(2, \mathbb{R})$ Haar measure $\rho(K, \lambda)$ of $\lambda$-almost-symmetries among
all compact convex bodies $K \subset \mathbb{R}^2$ containing the origin in their interior, for
every $\lambda \ge 1$?
-/
@[category research solved, AMS 28 52, question, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-160754/blob/25cf28d9816b1b91acfaf3f327091ca5a58d5563/Mathoverflow160754.lean#L3914"]
theorem mathoverflow_160754 :
    ∀ (K : Set (Fin 2 → ℝ)), Convex ℝ K → IsCompact K → (0 : Fin 2 → ℝ) ∈ interior K →
      ∀ lam : ℝ, 1 ≤ lam → rho K lam ≤ rho disk lam := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
The closed Euclidean unit disk maximizes the orientation-preserving Haar measure
$\rho^{+}(K, \lambda)$ among all compact convex bodies $K \subset \mathbb{R}^2$ containing the
origin in their interior, for every $\lambda \ge 1$.
-/
@[category research solved, AMS 28 52, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-160754/blob/25cf28d9816b1b91acfaf3f327091ca5a58d5563/Mathoverflow160754.lean#L3443"]
theorem mathoverflow_160754.variants.rhoPos_le (K : Set (Fin 2 → ℝ)) (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (h0 : (0 : Fin 2 → ℝ) ∈ interior K) (lam : ℝ) (hlam : 1 ≤ lam) :
    rhoPos K lam ≤ rhoPos disk lam := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
The closed Euclidean unit disk maximizes the orientation-reversing Haar measure
$\rho^{-}(K, \lambda)$ among all compact convex bodies $K \subset \mathbb{R}^2$ containing the
origin in their interior, for every $\lambda \ge 1$.
-/
@[category research solved, AMS 28 52, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-160754/blob/25cf28d9816b1b91acfaf3f327091ca5a58d5563/Mathoverflow160754.lean#L3465"]
theorem mathoverflow_160754.variants.rhoNeg_le (K : Set (Fin 2 → ℝ)) (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (h0 : (0 : Fin 2 → ℝ) ∈ interior K) (lam : ℝ) (hlam : 1 ≤ lam) :
    rhoNeg K lam ≤ rhoNeg disk lam := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
For every $\lambda \ge 1$, the $\mathrm{GL}(2, \mathbb{R})$ Haar measure of the
$\lambda$-almost-symmetry shell of the closed Euclidean unit disk is
$\rho(D, \lambda) = 4\pi^2(\lambda^2 - \lambda^{-2} - 4\log\lambda)$.
-/
@[category research solved, AMS 28 52, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-160754/blob/25cf28d9816b1b91acfaf3f327091ca5a58d5563/Mathoverflow160754.lean#L3894"]
theorem mathoverflow_160754.variants.rho_disk (lam : ℝ) (hlam : 1 ≤ lam) :
    rho disk lam =
      ENNReal.ofReal (4 * π ^ 2 * (lam ^ 2 - (lam ^ 2)⁻¹ - 4 * Real.log lam)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Sharp two-dimensional de Sitter slab inequality: in cylindrical coordinates on
$\mathrm{dS}^2 \subset \mathbb{R}^{2,1}$, every measurable set
$F \subseteq [0, 2\pi) \times \mathbb{R}$ whose pairwise Lorentzian inner products satisfy
$|\langle \varpi(p), \varpi(q)\rangle_{2,1}| \le 1 + 2 H^2$ ($H \ge 0$) has
$\mathrm{vol}(F) \le 4\pi H$ (with equality for the standard slab $[0, 2\pi) \times [-H, H]$).
-/
@[category research solved, AMS 28 52, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-160754/blob/25cf28d9816b1b91acfaf3f327091ca5a58d5563/Mathoverflow160754.lean#L458"]
theorem mathoverflow_160754.variants.de_sitter_slab_ineq {F : Set (ℝ × ℝ)} {H : ℝ}
    (hFm : MeasurableSet F) (hFsub : F ⊆ Ico 0 (2 * π) ×ˢ univ) (hH : 0 ≤ H)
    (hlip : ∀ p ∈ F, ∀ q ∈ F, |lorentzIP (dsCyl p) (dsCyl q)| ≤ 1 + 2 * H ^ 2) :
    volume F ≤ ENNReal.ofReal (4 * π * H) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Sharp circle-cotangent inequality: for every $H \ge 0$, $M > 0$, and $\pi$-periodic function
$c : \mathbb{R} \to \mathbb{R}$ bounded by $|c| \le M$, interval-integrable on $[0, \pi]$, and
satisfying $(c(u) - q)(c(v) + q) \le H^2(1 + q^2)$ for all $0 < v - u < \pi$ with
$q = \cos(v - u) / \sin(v - u)$, one has $\int_0^{\pi} c(u)\,du \le \pi H$.
-/
@[category research solved, AMS 28 52, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-160754/blob/25cf28d9816b1b91acfaf3f327091ca5a58d5563/Mathoverflow160754/HyperbolicAndCotangent.lean#L6284"]
theorem mathoverflow_160754.variants.circle_cotangent_ineq {c : ℝ → ℝ} {H M : ℝ}
    (hH : 0 ≤ H) (hM : 0 < M) (hper : ∀ u, c (u + π) = c u) (hbdd : ∀ u, |c u| ≤ M)
    (hint : IntervalIntegrable c volume 0 π)
    (hcot : ∀ u v, 0 < v - u → v - u < π →
      let q := Real.cos (v - u) / Real.sin (v - u)
      (c u - q) * (c v + q) ≤ H ^ 2 * (1 + q ^ 2)) :
    ∫ u in (0 : ℝ)..π, c u ≤ π * H := by
  sorry

end Mathoverflow160754

end
