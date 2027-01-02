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
# The star chromatic index of complete graphs

A *star edge-colouring* of a graph is a proper edge-colouring with no bichromatic path of length
four (four edges, five vertices) and no bichromatic cycle of length four. The least number of
colours in a star edge-colouring of $G$ is the *star chromatic index* $\chi'_{st}(G)$.

Dvořák, Mohar and Šámal proved
$(2 + o(1)) n \le \chi'_{st}(K_n) \le n \cdot 2^{O(\sqrt{\log n})}$
and asked whether $\chi'_{st}(K_n)$ is linear in $n$. Equivalently, the Open Problem Garden asks
whether the edges of $K_n$ can be star edge-coloured with $O(n)$ colours.

*References:*
* [DMS13] Dvořák, Z., Mohar, B. and Šámal, R. (2013). "Star chromatic index." *J. Graph Theory*
  72(3), pp. 313--326. [arXiv:1011.3376](https://arxiv.org/abs/1011.3376)
* [OPG] *Star chromatic index of complete graphs*, Open Problem Garden.
  [openproblemgarden.org](https://openproblemgarden.org/op/star_chromatic_index_of_complete_graphs)
-/

@[expose] public section

open SimpleGraph
namespace Arxiv.«1011.3376»

/-- `K_2` has a single edge, so it is star edge-colourable with one colour. -/
@[category test, AMS 5]
theorem starEdgeColorable_complete_two :
    StarEdgeColorable (completeGraph (Fin 2)) 1 := by
  refine ⟨fun _ => 0, ⟨?_, ?_, ?_⟩⟩
  · intro e₁ e₂ hne hadj
    exfalso
    apply hne
    apply Subtype.ext
    revert e₁ e₂
    rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        simp [completeGraph] at h₁ h₂
        have hab : a ≠ b := h₁
        have hcd : c ≠ d := h₂
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
  · intro a b p hp hl
    have hlen : p.length < 2 := by
      have := hp.length_lt (V := Fin 2)
      simpa using this
    omega
  · intro a p hp hl
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hcard : p.support.tail.Nodup := hp.support_nodup
    have hle : p.support.tail.length ≤ 2 := by
      simpa using hcard.length_le_card
    have hsup : p.support.tail.length = p.length := by
      simp [Walk.length_support]
    omega

/--
**Star chromatic index of complete graphs (Dvořák, Mohar and Šámal [DMS13]).**

Is the star chromatic index of the complete graph $K_n$ linear in $n$? Equivalently, does there
exist a constant $C$ such that for every $n$, $K_n$ has a star edge-colouring with at most
$C \cdot n$ colours?
-/
@[category research open, question, AMS 5]
theorem star_chromatic_index_complete_graphs_linear :
    ∃ C : ℕ, ∀ n : ℕ, StarEdgeColorable (completeGraph (Fin n)) (C * n) := by
  sorry

end Arxiv.«1011.3376»
