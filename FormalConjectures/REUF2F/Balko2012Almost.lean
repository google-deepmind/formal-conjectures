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
# Almost Monochromatic Partitions of Two-Colored Planar Points Sets

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Martin Balko and Martin Bohm.
Origin: [DIMACS-DIMATIA International REU 2012](https://iti.mff.cuni.cz/series/2012/569.pdf).
Reference: M. Balko and M. Bohm, *Almost monochromatic partitions of two-colored planar points
sets*, in J. Cibulka (ed.), DIMACS-DIMATIA International REU 2012, IUUK-ITI Series 2012-569,
8-15.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Balko2012Almost
open Finset

/-- **Conjecture 1.9**. Every two-colored planar point set in general position has a
convex-hull-disjoint partition with at most `k` stains per part and at most `3 ⌈n / (6k + 5)⌉`
parts.

The source prints a question mark after the conjectured bound; the empty set is included
vacuously. -/
@[category research open, AMS 5 52]
theorem conjecture_1_9 (k : ℕ)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (color : EuclideanSpace ℝ (Fin 2) → Bool)
    (hgeneral : ∀ T : Finset (EuclideanSpace ℝ (Fin 2)),
      T ⊆ S → #T = 3 → AffineIndependent ℝ (fun x : T ↦ x.val)) :
    ∃ P : Finpartition S,
      (∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B →
        Disjoint (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))))
          (convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      (∀ A ∈ P.parts,
        #{x ∈ A | color x = true} ≤ k ∨
        #{x ∈ A | color x = false} ≤ k) ∧
      #P.parts ≤ 3 * Nat.ceil ((#S : ℝ) / (6 * (k : ℝ) + 5)) := by
  sorry

end REUF2F.Balko2012Almost
