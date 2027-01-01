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
# Nešetřil's pentagon problem

Nešetřil asked whether every cubic graph of sufficiently large girth has a homomorphism to the
$5$-cycle $C_5$ [Ne99]. Brooks' theorem gives a positive answer for $C_3$. Hatami [Ha05] proved
that there are cubic graphs of arbitrarily large girth with no homomorphism to $C_7$. These
graphs also admit no homomorphism to $C_n$ for any odd $n \ge 7$, since $C_n$ maps to $C_7$.
Thus $C_5$ is the only open case among odd cycles [DS11].

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/pentagon_problem)
* [Ne99] Nešetřil, J. (1999). "Aspects of structural combinatorics (graph homomorphisms and their
  use)." *Taiwanese J. Math.* 3, pp. 381--423.
* [Ha05] Hatami, H. (2005). "Random cubic graphs are not homomorphic to the cycle of size 7."
  *J. Combin. Theory Ser. B* 93, pp. 319--325.
  [arXiv:math/0701013](https://arxiv.org/abs/math/0701013)
* [DS11] DeVos, M., Šámal, R. (2011). "High-girth cubic graphs are homomorphic to the Clebsch
  graph." *J. Graph Theory* 66, pp. 241--259.
  [arXiv:math/0602580](https://arxiv.org/abs/math/0602580)
-/

@[expose] public section

open SimpleGraph

namespace PentagonProblem

/--
**Nešetřil's pentagon problem.** Is there a $g$ such that every cubic graph of girth at least
$g$ has a homomorphism to the $5$-cycle $C_5$ [Ne99]?
-/
@[category research open, question, AMS 5]
theorem pentagon_problem :
    ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → (g : ℕ∞) ≤ G.egirth → Nonempty (G →g cycleGraph 5) := by
  sorry

/-- By Brooks' theorem, every cubic graph of girth at least $4$ is $3$-colourable, that is, it
has a homomorphism to $C_3 = K_3$. -/
@[category textbook, AMS 5]
theorem pentagon_problem.variants.three_cycle (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) (hg : 4 ≤ G.egirth) :
    Nonempty (G →g cycleGraph 3) := by
  classical
  rw [cycleGraph_three_eq_top]
  refine (colorable_iff_forall_connectedComponent (G := G) (n := 3)).mpr fun D ↦ ?_
  have tri (x y z : V) (h : G.Adj x y) (k : G.Adj x z) (l : G.Adj y z) : False := by
    obtain ⟨_, p, hp, he⟩ := is3Clique_iff_exists_cycle_length_three.mp
      ⟨_, is3Clique_triple_iff.mpr ⟨h, k, l⟩⟩
    exact absurd (hg.trans hp.egirth_le_length) (by norm_num [he])
  let P (S : Set V) := D.out ∈ S ∧ ∃ v ∈ S,
    (∀ x ∈ S, ∀ y ∈ S, G.Adj v x → G.Adj v y → x = y) ∧
    ∀ p : V → Prop, p v → (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → p x → p y) → ∀ x ∈ S, p x
  obtain ⟨S, ⟨hr, v, hv, hl, hc⟩, hm⟩ := exists_maximal_of_wellFoundedGT P
    ⟨{D.out}, ⟨by simp, D.out, by simp⟩⟩
  have edge (x y : V) (hx : x ∈ S) (hy : y ∉ S) (h : G.Adj x y) : G.Adj v y := by
    by_contra hn
    exact hy (hm (y := insert y S) ⟨by grind, v, by grind, by grind,
      fun p hp ↦ by specialize hc p hp; grind⟩ (by grind) (by simp))
  have stop (x y : V) (hx : x ∉ S) (h : G.Adj v x) (k : G.Adj x y) : y ∈ S := by
    by_contra hy
    have hn : ∀ z ∈ S, ¬ G.Adj z y := fun z hz e ↦ tri v x y h (edge z y hz hy e) k
    exact hy (hm (y := insert y (insert x S)) ⟨by grind, y, by grind,
      by grind [Adj.symm], fun p ↦ by specialize hc p; grind [Adj.symm]⟩ (by grind) (by simp))
  have cover (x : V) (hx : x ∈ D) : x ∈ S ∨ G.Adj v x := by
    obtain ⟨p⟩ := D.reachable_of_mem_supp hx (show D.out ∈ D.supp from D.out_eq)
    generalize D.out = z at hr p
    clear hx
    induction p with grind [Adj.symm]
  let good (T : Set V) := ∃ f : V → Fin 3, (∀ x ∉ S, f x = 0) ∧
    ∀ x ∈ T, ∀ y, y ∈ T ∨ y ∉ S → G.Adj x y → f x ≠ f y
  suffices good S by
    obtain ⟨f, _, hf⟩ := this
    exact ⟨Coloring.mk (fun x ↦ f x) (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ (h : G.Adj x y); grind [Adj.symm])⟩
  by_contra bad
  obtain ⟨T, ht, hbad, hmin⟩ := exists_minimal_le_of_wellFoundedLT (fun T ↦ ¬ good T) S bad
  have step (x) (hx : x ∈ T) : x ≠ v ∧ ∀ y ∈ S, G.Adj x y → y ∈ T := by
    obtain ⟨f, hf, he⟩ : good (T \ {x}) :=
      Classical.byContradiction fun h ↦ (hmin h Set.sdiff_subset hx).2 rfl
    have all (i : Fin 3) : ∃ y, (y ∈ T ∨ y ∉ S) ∧ G.Adj x y ∧ f y = i := by
      by_contra! hi
      exact hbad ⟨fun z ↦ if z = x then i else f z, by grind, by grind [Adj.symm]⟩
    obtain ⟨a, b, c, _, _, _, habc⟩ := (Finset.card_eq_three (s := G.neighborFinset x)).mp (hG x)
    simp only [Finset.ext_iff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at habc
    have := all 0; have := all 1; have := all 2
    grind
  specialize hc (fun x ↦ x ∉ T) (by grind) (by grind [Adj.symm])
  exact hbad ⟨fun _ ↦ 0, by simp, by grind⟩

/-- A weaker question from the Open Problem Garden: is there a $g$ such that every cubic graph of
girth at least $g$ has a homomorphism to the Petersen graph? A positive answer to the pentagon
problem implies it, since $C_5$ is a subgraph of the Petersen graph. -/
@[category research open, question, AMS 5]
theorem pentagon_problem.variants.petersen :
    ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → (g : ℕ∞) ≤ G.egirth → Nonempty (G →g petersenGraph) := by
  sorry

end PentagonProblem
