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
public import FormalConjectures.ErdosProblems.«631»

/-!
# Degree-truncated list colouring of planar graphs

Huijuan Xu, Huan Zhou, Jialu Zhu and Xuding Zhu, *Tighter Bounds on the
Degree-Truncated Choice Number of Planar Graphs*.

*References:*
- [arXiv:2606.06216v1, Conjecture 1](https://arxiv.org/pdf/2606.06216v1#page=3)
-/

@[expose] public section

namespace Arxiv.«2606.06216»

/--
Conjecture 1: every finite simple $3$-connected non-complete planar graph
admits a proper colouring from any assignment of lists of colours giving
each vertex $v$ at least $\min\{10,\deg(v)\}$ choices. Here $3$-connected
means having more than three vertices and remaining connected after deleting
fewer than three vertices. By Fáry's theorem we may use straight-line drawings.
-/
@[category research open, AMS 5]
theorem degree_truncated_ten_choosable {n : ℕ} (G : SimpleGraph (Fin n))
    (hc : G.IsKConnected 3) (hne : G ≠ ⊤) (hp : Erdos631.HasPlanarDrawing G)
    (L : Fin n → Finset ℕ)
    (hL : ∀ v, min 10 (G.neighborSet v).ncard ≤ (L v).card) :
    ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v := by
  sorry

end Arxiv.«2606.06216»
