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
# Erdős Problem 631

*References:*
- [erdosproblems.com/631](https://www.erdosproblems.com/631)
- [ERT80] Erdős, Paul and Rubin, Arthur L. and Taylor, Herbert, *Choosability in graphs*.
  Proceedings of the West Coast Conference on Combinatorics, Graph Theory and Computing (1979),
  Congress. Numer. XXVI (1980), 125-157. [PDF](https://www.renyi.hu/~p_erdos/1980-07.pdf)
- [Th94] Thomassen, Carsten, *Every planar graph is $5$-choosable*. J. Combin. Theory Ser. B
  (1994), 180-181.
- [Vo93] Voigt, Margit, *List colourings of planar graphs*. Discrete Math. (1993), 215-219.
- [Gu96] Gutner, Shai, *The complexity of planar graph choosability*. Discrete Math. (1996),
  119-130.
-/

@[expose] public section

open SimpleGraph

namespace Erdos631

/-- A straight-line planar drawing of a graph on `Fin n`: distinct points in the plane, such that
no edge passes through a vertex other than its endpoints, and two distinct edges meet only at a
common endpoint. By Fáry's theorem, a finite simple graph is planar if and only if it has such a
drawing. -/
def HasPlanarDrawing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
    (∀ a b v, G.Adj a b → p v ∈ segment ℝ (p a) (p b) → v = a ∨ v = b) ∧
    (∀ a b c d, G.Adj a b → G.Adj c d → ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      ∀ x ∈ segment ℝ (p a) (p b), x ∈ segment ℝ (p c) (p d) →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = p v)

/--
The list chromatic number $\chi_L(G)$ is defined to be the minimal $k$ such that for any
assignment of a list of $k$ colours to each vertex of $G$ (perhaps different lists for different
vertices) a colouring of each vertex by a colour on its list can be chosen such that adjacent
vertices receive distinct colours. Does every planar graph $G$ have $\chi_L(G)\leq 5$?

The answer is yes: Thomassen [Th94] proved that $\chi_L(G)\leq 5$ if $G$ is planar.
-/
@[category research solved, question, AMS 5]
theorem erdos_631.parts.i :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hG : HasPlanarDrawing G),
      G.listChromaticNumber ≤ 5 := by
  sorry

/--
Is this best possible?

The answer is yes: Voigt [Vo93] constructed a planar graph with $\chi_L(G)=5$. A simpler
construction was given by Gutner [Gu96].
-/
@[category research solved, question, AMS 5]
theorem erdos_631.parts.ii :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), HasPlanarDrawing G ∧ G.listChromaticNumber = 5 := by
  sorry

end Erdos631
