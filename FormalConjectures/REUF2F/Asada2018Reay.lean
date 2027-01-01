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
# On Reay's Relaxed Tverberg Conjecture and Generalizations of Conway's Thrackle Conjecture

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Megumi Asada, Ryan Chen, Florian Frick, Frederick Huang, Maxwell Polevy,
David Stoner, Ling Hei Tsang, and Zoe Wellner.
Origin: [Cornell SPUR
2016](https://math.cornell.edu/history-reu-and-spur-programs-department-mathematics).
Reference: M. Asada, R. Chen, F. Frick, F. Huang, M. Polevy, D. Stoner, L. H. Tsang, and
Z. Wellner, *On Reay's relaxed Tverberg conjecture and generalizations of Conway's thrackle
conjecture*, arXiv:1608.04279.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Asada2018Reay
open Finset

open scoped Classical in
/-- **Conjecture 4.1**. A planar thrackle of convex hulls with a finite
transversal set has at most as many convex sets as vertices. -/
@[category research open, AMS 5 52]
theorem conjecture_4_1_convex_set_thrackle_bound
    {m : ℕ} (W V : Finset (EuclideanSpace ℝ (Fin 2)))
    (A : Fin m → Finset (EuclideanSpace ℝ (Fin 2)))
    (hV : V ⊆ W)
    (hA_subset : ∀ i : Fin m, A i ⊆ V)
    (hA_nonempty : ∀ i : Fin m, (A i).Nonempty)
    (hdistinct :
      Function.Injective (fun i : Fin m ↦
        convexHull ℝ (A i : Set (EuclideanSpace ℝ (Fin 2)))))
    (hpair : ∀ i j : Fin m, i ≠ j →
      #{p ∈ W | p ∈ convexHull ℝ (A i : Set (EuclideanSpace ℝ (Fin 2))) ∧
        p ∈ convexHull ℝ (A j : Set (EuclideanSpace ℝ (Fin 2)))} = 1) :
    m ≤ #V := by
  sorry

end REUF2F.Asada2018Reay
