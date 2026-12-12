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
# Erdős Problem 759

*References:*
- [erdosproblems.com/759](https://www.erdosproblems.com/759)
- [ErGi93] Erdős, P. and Gimbel, J., *Some problems and results in cochromatic theory*.
  Quo vadis, graph theory? (1993), 261-264.
- [Gi86] Gimbel, J., *Three extremal problems in cochromatic theory*. Rostock. Math. Kolloq.
  (1986), 73-78.
- [GiTh97] Gimbel, J. and Thomassen, C., *Coloring graphs with fixed genus and girth*.
  Trans. Amer. Math. Soc. (1997), 4555-4564.
-/

@[expose] public section

open Filter Asymptotics SimpleGraph

namespace Erdos759

/-- $z(S_n)$: the maximum cochromatic number $\zeta(G)$ of a finite graph $G$ that embeds in the
orientable surface $S_n$ of genus $n$. The set is bounded, since $\zeta(G) \leq \chi(G)$ and the
chromatic number of graphs on $S_n$ is bounded by Heawood's bound. -/
noncomputable def z (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
    G.EmbedsInOrientableSurface n ∧ G.cochromaticNumber = k}

/--
The cochromatic number of $G$, denoted by $\zeta(G)$, is the minimum number of colours needed to
colour the vertices of $G$ such that each colour class induces either a complete graph or empty
graph. Let $z(S_n)$ be the maximum value of $\zeta(G)$ over all graphs $G$ which can be embedded
on $S_n$, the orientable surface of genus $n$. Determine the growth rate of $z(S_n)$.

Solved by Gimbel and Thomassen [GiTh97], who proved
$$z(S_n) \asymp \frac{\sqrt{n}}{\log n}.$$
-/
@[category research solved, AMS 5]
theorem erdos_759 : (fun n ↦ (z n : ℝ)) =Θ[atTop] fun n ↦ √n / Real.log n := by
  sorry

/--
Gimbel [Gi86] proved
$$\frac{\sqrt{n}}{\log n} \ll z(S_n) \ll \sqrt{n}.$$
-/
@[category research solved, AMS 5]
theorem erdos_759.variants.gimbel :
    (fun n : ℕ ↦ √n / Real.log n) =O[atTop] (fun n ↦ (z n : ℝ)) ∧
      (fun n ↦ (z n : ℝ)) =O[atTop] fun n : ℕ ↦ √n := by
  sorry

end Erdos759
