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
# Covering the unit ball by planks through given points

Michael Werman, *Planks through points: covering by spanned flats, optimal and random*.

*References:*
- [arXiv:2612.32629v1, Conjecture 2](https://arxiv.org/pdf/2612.32629v1#page=2)
-/

@[expose] public section

namespace Arxiv.«2612.32629»

/-- A half-width $r$ is feasible in dimension $d$ if there are $d+1$ distinct points
in the closed unit ball such that every point of the ball is within distance $r$ of
a hyperplane spanned by an affinely independent $d$-subset of the chosen points. -/
def Feasible (d : ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = d + 1 ∧
    (∀ p ∈ P, ‖p‖ ≤ 1) ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 →
      ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S ⊆ P ∧ S.card = d ∧
        AffineIndependent ℝ (fun p : ↥S ↦ p.val) ∧
        ∃ y ∈ affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d))), dist x y ≤ r

/-- Widening all planks preserves the cover. -/
@[category test, AMS 52]
theorem feasible_mono {d : ℕ} {r s : ℝ} (hr : Feasible d r) (hrs : r ≤ s) :
    Feasible d s := by
  obtain ⟨hr, P, hc, hp, h⟩ := hr
  refine ⟨hr.trans hrs, P, hc, hp, ?_⟩
  intro x hx
  obtain ⟨S, hs, hd, hi, y, hy, hxy⟩ := h x hx
  exact ⟨S, hs, hd, hi, y, hy, hxy.trans hrs⟩

/--
Werman's Conjecture 2: in every dimension $d\ge 2$, the infimum of feasible
half-widths for $d+1$ points is $\sin(\pi/(2(d+1)))$. The lower bound is open
for $d\ge 4$.
-/
@[category research open, AMS 52]
theorem spanned_planks (d : ℕ) (hd : 2 ≤ d) :
    IsGLB {r | Feasible d r} (Real.sin (Real.pi / (2 * (d + 1 : ℝ)))) := by
  sorry

end Arxiv.«2612.32629»
