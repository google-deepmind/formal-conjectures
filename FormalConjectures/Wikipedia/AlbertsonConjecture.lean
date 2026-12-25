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
# Albertson's conjecture

The *crossing number* $\operatorname{cr}(G)$ of a graph $G$ is the least number of crossings in a
drawing of $G$ in the plane.

**Albertson's conjecture** (Albertson, 2007) says that among all graphs with chromatic number $n$,
the complete graph $K_n$ has the smallest crossing number: if $\chi(G) \ge n$, then
$\operatorname{cr}(G) \ge \operatorname{cr}(K_n)$.

The conjecture holds for $n \le 24$ (Cranston, 2025). The case $n = 5$ is equivalent to the four
colour theorem.

*References:*
- [Wikipedia: Albertson conjecture](https://en.wikipedia.org/wiki/Albertson_conjecture)
- [Wikipedia: Crossing number (graph theory)](https://en.wikipedia.org/wiki/Crossing_number_(graph_theory))
- [ACF09] M. O. Albertson, D. W. Cranston and J. Fox, *Crossings, colorings, and cliques*,
  Electron. J. Combin. 16 (2009), R45.
- [Cr25] D. W. Cranston, *Albertson's conjecture for $n \le 24$* (2025),
  [arXiv:2512.08020](https://arxiv.org/abs/2512.08020).
-/

@[expose] public section

noncomputable section

open SimpleGraph

namespace AlbertsonConjecture

/-- The complete graph $K_n$. -/
@[category API, AMS 5]
abbrev complete (n : ℕ) : SimpleGraph (Fin n) := ⊤

/--
**Albertson's conjecture** (Albertson, 2007).

Among all graphs with chromatic number at least $n$, the complete graph $K_n$ has the smallest
crossing number: if $n \le \chi(G)$, then $\operatorname{cr}(K_n) \le \operatorname{cr}(G)$.
-/
@[category research open, AMS 5]
theorem albertson_conjecture (n : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : (n : ℕ∞) ≤ G.chromaticNumber) :
    crossingNumber (complete n) ≤ crossingNumber G := by
  sorry

/-- The complete graph $K_n$ has chromatic number $n$. -/
@[category test, AMS 5]
theorem chromaticNumber_complete (n : ℕ) : (complete n).chromaticNumber = n := by
  simp [complete]

/-- The triangle $K_3$ has crossing number $0$: it is planar. -/
@[category test, AMS 5]
theorem crossingNumber_complete_three : crossingNumber (complete 3) = 0 :=
  crossingNumber_top_fin_three

/-- The case $n = 3$ of Albertson's conjecture holds, since $\operatorname{cr}(K_3) = 0$. -/
@[category test, AMS 5]
theorem albertson_three {V : Type} [Fintype V] (G : SimpleGraph V)
    (_h : (3 : ℕ∞) ≤ G.chromaticNumber) :
    crossingNumber (complete 3) ≤ crossingNumber G := by
  rw [crossingNumber_complete_three]
  exact Nat.zero_le _

end AlbertsonConjecture

end

