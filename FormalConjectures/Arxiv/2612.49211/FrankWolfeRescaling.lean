/-
Copyright 2027 The Formal Conjectures Authors.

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
# Pointwise lower bounds after rescaling Gaussian polytopes

Tobias Harks and Joscha Prochno, *High-Dimensional Geometry and Smoothed Complexity
of Frank–Wolfe Dynamics*, [arXiv:2612.49211v1](https://arxiv.org/abs/2612.49211v1).

Section 8, p. 37, asks whether the pointwise lower bound in Theorem B survives the
simultaneous rescalings in Proposition 6.1 without the near-equality condition (43).
-/

@[expose] public section

namespace Arxiv.«2612.49211»

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Frank–Wolfe dynamics (FW) with a vertex oracle. At each step the oracle may
select any minimizing vertex of $K$, including when several vertices tie. -/
def IsVertexRun {d : ℕ} (K : Set (E d)) (A : E d →ₗ[ℝ] E d) (x w : ℕ → E d) : Prop :=
  x 0 ∈ K ∧ ∀ n : ℕ, w n ∈ K.extremePoints ℝ ∧
    (∀ y ∈ K, ⟪A (x n), w n⟫ ≤ ⟪A (x n), y⟫) ∧
    let γ := 1 / ((n : ℝ) + 1)
    x (n + 1) = (1 - γ) • x n + γ • w n

/-- At time zero the step size is one, so the first iterate is the first oracle answer. -/
@[category test, AMS 90]
theorem IsVertexRun.first_step {d : ℕ} {K : Set (E d)} {A : E d →ₗ[ℝ] E d} {x w : ℕ → E d}
    (h : IsVertexRun K A x w) : x 1 = w 0 := by
  simpa using (h.2 0).2.2

/-- Fix $\lambda > 2$, $L \ge 1$ and $0 < u \le v$. Let $A$ satisfy (2) and draw
$\lceil \lambda d \rceil$ independent $N(0,I_d/d)$ columns $X_i$.
With probability at least $1-e^{-cd}$, does every vertex run on the convex hull of
$t_i X_i$ satisfy $\|x_k\|_2 \ge c/\sqrt{k}$ for all $1 \le k \le d$,
simultaneously for all $t_i \in [u,v]$ chosen after observing the sample?
The constant and dimension threshold must be uniform in the deterministic operator $A$. -/
@[category research open, question, AMS 52 60 90]
theorem pointwise_lower_bound_after_rescaling :
    ∀ a L u v : ℝ, 2 < a → 1 ≤ L → 0 < u → u ≤ v →
      ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d ≥ d₀,
        ∀ A : E d →ₗ[ℝ] E d, (∀ y, ‖y‖ ^ 2 ≤ ⟪A y, y⟫ ∧ ‖A y‖ ≤ L * ‖y‖) →
          let m := ⌈a * d⌉₊
          let μ := Measure.pi fun _ : Fin m ↦
            Measure.pi fun _ : Fin d ↦ gaussianReal 0 (d : ℝ≥0)⁻¹
          ∃ G : Set (Fin m → Fin d → ℝ), MeasurableSet G ∧
            1 - Real.exp (-c * d) ≤ μ.real G ∧
            ∀ X ∈ G, ∀ t : Fin m → ℝ, (∀ i, t i ∈ Set.Icc u v) →
              let K := convexHull ℝ (Set.range fun i ↦ t i • WithLp.toLp 2 (X i))
              ∀ x w, IsVertexRun K A x w → ∀ k ∈ Set.Icc 1 d, c / Real.sqrt k ≤ ‖x k‖ := by
  sorry

end Arxiv.«2612.49211»
