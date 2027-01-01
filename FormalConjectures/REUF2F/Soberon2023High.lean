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
# High-dimensional envy-free partitions

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Pablo Soberon and Christina Yu.
Origin: [NYC Discrete Math REU 2023](https://geometrynyc.wixsite.com/home/previous-years).
Reference: P. Soberon and C. Yu, *High-dimensional envy-free partitions*, arXiv:2311.09905v1
(2023), 14 pp.
-/

@[expose] public section

namespace REUF2F.Soberon2023High
open MeasureTheory

/-- A convex partition: closed convex pieces covering the space with pairwise disjoint
interiors (p. 2). -/
def IsConvexPartition {d n : ℕ} (C : Fin n → Set (Fin d → ℝ)) : Prop :=
  (∀ i, IsClosed (C i) ∧ Convex ℝ (C i)) ∧
    (⋃ i, C i) = Set.univ ∧
    Pairwise (fun i j ↦ Disjoint (interior (C i)) (interior (C j)))

/-- An envy-free partition: a bijective allocation gives each measure a piece of maximal value
among all pieces (p. 2). -/
def IsEnvyFree {d n : ℕ} (C : Fin n → Set (Fin d → ℝ))
    (μ : Fin n → Measure (Fin d → ℝ)) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ i j, μ i (C j) ≤ μ i (C (π i))

/-- **Conjecture 5.1** (p. 12). Any `d` groups of `n` absolutely continuous probability measures
on real `d`-space admit one convex partition that is envy-free for every group. -/
@[category research open, AMS 52]
theorem simultaneous_envy_free_convex_partition {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (μ : Fin d → Fin n → Measure (Fin d → ℝ))
    (hprob : ∀ r i, IsProbabilityMeasure (μ r i))
    (hac : ∀ r i, μ r i ≪ volume) :
    ∃ C : Fin n → Set (Fin d → ℝ), IsConvexPartition C ∧
      ∀ r, IsEnvyFree C (μ r) := by
  sorry

end REUF2F.Soberon2023High
