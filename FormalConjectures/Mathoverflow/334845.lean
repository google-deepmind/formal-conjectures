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
# Visibility in a growing orchard

*Reference:* [mathoverflow/334845](https://mathoverflow.net/questions/334845)
asked by user [*Joseph O'Rourke*](https://mathoverflow.net/users/6094/joseph-orourke)

Trees are planted at random in the first quadrant with mean density $d$ per unit lattice square
(a Poisson point process of intensity $d$). All trees are disks of radius $r$. A tree is visible if
some point of its bounding circle has a clear line of sight to the origin. Let $V(r)$ be the number
of visible trees. Question Q1 asks for the form of $V(r)$ as $r$ grows from $0$: "Perhaps
$V(r) \sim 1/r^2$?". The question's update fits the data to $V(r) = \pi / (4 d r^2)$, and a posted
answer derives this value heuristically.

Modelling: each unit square $[i, i+1] \times [j, j+1]$, $i, j \in \mathbb{N}$, independently
receives a $\mathrm{Poisson}(d)$ number of trees at independent uniform positions. A tree is visible
when some point $p$ of its circle is joined to the origin by a segment that meets no open disk of
any tree, its own included. $V(r)$ counts visible trees in $\mathbb{N}_\infty$, and we use its
expectation.
-/

@[expose] public section

namespace Mathoverflow334845

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The randomness of one unit lattice square: a number of trees and a sequence of positions in
the unit square, of which the first `count` are used. -/
abbrev Cell := ℕ × (ℕ → unitInterval × unitInterval)

/-- Law of one cell: a $\mathrm{Poisson}(d)$ count, independent of i.i.d. uniform positions. -/
noncomputable def cellLaw (d : ℝ≥0) : Measure Cell :=
  (poissonMeasure d).prod
    (Measure.infinitePi fun _ : ℕ => (volume : Measure (unitInterval × unitInterval)))

/-- An orchard: one cell for each unit square $[i, i+1] \times [j, j+1]$ of the first quadrant. -/
abbrev Orchard := ℕ × ℕ → Cell

/-- The random orchard of mean density $d$: independent cells. -/
noncomputable def orchardLaw (d : ℝ≥0) : Measure Orchard :=
  Measure.infinitePi fun _ : ℕ × ℕ => cellLaw d

/-- A potential tree: its square $(i, j)$ and its number $k$ in that square. -/
abbrev TreeIndex := ℕ × ℕ × ℕ

/-- $(i, j, k)$ is a tree when $k$ is less than the count of square $(i, j)$. -/
def IsTree (ω : Orchard) (t : TreeIndex) : Prop :=
  t.2.2 < (ω (t.1, t.2.1)).1

/-- The centre of a tree: the corner $(i, j)$ of its square plus its uniform offset. -/
def center (ω : Orchard) (t : TreeIndex) : Plane :=
  !₂[(t.1 : ℝ) + (((ω (t.1, t.2.1)).2 t.2.2).1 : ℝ),
     (t.2.1 : ℝ) + (((ω (t.1, t.2.1)).2 t.2.2).2 : ℝ)]

/-- Tree `t` is visible for radius `r`: some point `p` of its bounding circle sees the origin along
a segment that enters no open disk of radius `r` around any tree. -/
def Visible (ω : Orchard) (r : ℝ) (t : TreeIndex) : Prop :=
  IsTree ω t ∧ ∃ p : Plane, dist p (center ω t) = r ∧
    ∀ s, IsTree ω s → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω s)

/-- $V(r)$: the number of visible trees. -/
noncomputable def visibleCount (ω : Orchard) (r : ℝ) : ℕ∞ :=
  {t | Visible ω r t}.encard

/--
Q1: in the random orchard of density $d$, is $\mathbb{E}[V(r)] \sim c / r^2$ as $r \to 0^+$ for
some constant $0 < c < \infty$?
-/
@[category research open, question, AMS 52 60]
theorem expected_visible_inverse_square :
    ∀ d : ℝ≥0, 0 < d → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 2) *
          ∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal c)) := by
  sorry

/--
The constant fitted in the question: $\mathbb{E}[V(r)] \sim \pi / (4 d r^2)$ as $r \to 0^+$.
-/
@[category research open, AMS 52 60]
theorem expected_visible_asymptotic :
    ∀ d : ℝ≥0, 0 < d →
      Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 2) *
          ∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.pi / (4 * d)))) := by
  sorry

end Mathoverflow334845
