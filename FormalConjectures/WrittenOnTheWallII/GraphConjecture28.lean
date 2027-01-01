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
# Written on the Wall II - Conjecture 28

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture28

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 28](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \ge \mathrm{dist}_{\min}(A) + \mathrm{dist}_{\min}(M)^{1/4},$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $A$ and $M$ are the sets of
vertices of minimum and maximum degree, and $\mathrm{dist}_{\min}(X)$ is the smallest distance
between two distinct vertices of $X$ ($0$ if $X$ has fewer than two vertices).

The claim is false. Take the vertices $0, \dots, 7$ and the edges $02, 04, 06, 07, 13, 15, 16, 17,
24, 26, 27, 35, 36, 37, 46, 57$. Here $b = 4$, $A = \{4, 5\}$ at distance $3$ and $M = \{6, 7\}$ at
distance $2$, so the right side is $3 + 2^{1/4} > 4$.
-/
@[category research solved, AMS 5]
theorem conjecture28 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
      let dA := sInf {d | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.dist u v = d}
      let dM := sInf {d | ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ G.dist u v = d}
      (dA : ℝ) + (dM : ℝ) ^ (1 / 4 : ℝ) ≤ G.b := by
  intro h
  -- Two cliques, each with vertex 3 joined to vertices 1 and 2 of the other.
  let G := fromRel fun u v : Bool × Fin 4 => u.1 = v.1 ∨ u.2 = 3 ∧ (v.2 = 1 ∨ v.2 = 2)
  have hc : G.Connected := by
    refine G.connected_iff_exists_forall_reachable.mpr ⟨(false, 3), fun v => ?_⟩
    have cover : ∀ v, G.Adj (false, 3) v ∨ ∃ w, G.Adj (false, 3) w ∧ G.Adj w v := by decide
    rcases cover v with hv | ⟨w, hw, hv⟩
    · exact hv.reachable
    · exact hw.reachable.trans hv.reachable
  specialize h _ G hc
  extract_lets A M dA dM at h
  have hA : A = {(false, 0), (true, 0)} := by decide
  have hM : M = {(false, 3), (true, 3)} := by decide
  have ha : 3 ≤ dA := by
    unfold dA
    refine le_csInf ⟨_, (false, 0), by decide, (true, 0), by decide, by decide, rfl⟩ ?_
    rintro _ ⟨u, hu, v, hv, hne, rfl⟩
    have sep : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ G.Adj u v ∧ ∀ w, ¬ (G.Adj u w ∧ G.Adj v w) := by
      rw [hA]; decide
    obtain ⟨hn, hw⟩ := sep u hu v hv hne
    have he : 2 < G.edist u v := (G.two_lt_edist_iff).mpr
      ⟨hne, hn, Set.eq_empty_of_forall_notMem fun w hw' => hw w (G.mem_commonNeighbors.mp hw')⟩
    rw [← (hc u v).coe_dist_eq_edist] at he
    exact_mod_cast he
  have hm : 2 ≤ dM := by
    unfold dM
    refine le_csInf ⟨_, (false, 3), by decide, (true, 3), by decide, by decide, rfl⟩ ?_
    rintro _ ⟨u, hu, v, hv, hne, rfl⟩
    have sep : ∀ u ∈ M, ∀ v ∈ M, ¬ G.Adj u v := by rw [hM]; decide
    exact hc.one_lt_dist_of_ne_of_not_adj hne (sep u hu v hv)
  have hb : G.largestInducedBipartiteSubgraphSize ≤ 4 := by
    apply csSup_le'
    rintro _ ⟨s, ⟨c⟩, rfl⟩
    -- In each clique, a proper coloring takes every color at most once.
    have hi : Function.Injective (fun v : ↥s => (v.val.1, c v)) := by
      intro u v huv
      obtain ⟨he, he'⟩ := Prod.mk.inj huv
      by_contra hne
      exact c.valid (show G.Adj u.val v.val from ⟨mt Subtype.ext hne, .inl (.inl he)⟩) he'
    simpa using Fintype.card_le_of_injective _ hi
  have hr := Real.one_lt_rpow (Nat.one_lt_cast.mpr hm) (by norm_num : (0 : ℝ) < 1 / 4)
  have hu : G.b ≤ 4 := by unfold b; exact_mod_cast hb
  linarith [show (3 : ℝ) ≤ dA by exact_mod_cast ha]

end WrittenOnTheWallII.GraphConjecture28
