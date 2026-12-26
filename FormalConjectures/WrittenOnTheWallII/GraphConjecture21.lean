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
# Written on the Wall II - Conjecture 21

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture21

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 21](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \ge \left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $b(G)$ is the order of a largest induced bipartite subgraph, $B$ is the periphery (the
vertices of largest eccentricity) and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the
positive distances $d(b, v)$ over ordered pairs with $b \in B$. The register writes the bound as
$b(G) \ge b(G) \ge \lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \rceil$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $0\text{-}4$, $0\text{-}7$,
$0\text{-}9$, $1\text{-}5$, $1\text{-}8$, $2\text{-}6$, $2\text{-}8$, $3\text{-}7$, $4\text{-}7$,
$4\text{-}9$, $5\text{-}8$, $6\text{-}9$ and $7\text{-}9$. Here $b = 7$, $B = \{1, 3, 5\}$ and
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 95/27$, so the right side is $8$.
-/
@[category research solved, AMS 5]
theorem conjecture21 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * avgB⌉ ≤ (G.largestInducedBipartiteSubgraphSize : ℤ) := by
  intro h
  -- A path with cliques on vertices 1–4 and 7–9.
  let G := fromRel fun u v : Fin 10 =>
    u.val + 1 = v.val ∨ (1 ≤ u ∧ v ≤ 4 ∧ u < v) ∨ (7 ≤ u ∧ u < v)
  have hc : G.Connected := by decide +kernel
  have hb : G.largestInducedBipartiteSubgraphSize ≤ 7 := by
    apply csSup_le'
    rintro _ ⟨s, ⟨c⟩, rfl⟩
    -- Reserve two slots per clique, one for each color, and one per remaining vertex.
    let slot (v : Fin 10) (i : Fin 2) : Fin 7 :=
      if i = 0 then ![0, 1, 1, 1, 1, 3, 4, 5, 5, 5] v else ![0, 2, 2, 2, 2, 3, 4, 6, 6, 6] v
    have sep : ∀ u v i j, slot u i = slot v j → u = v ∨ G.Adj u v ∧ i = j := by decide +kernel
    have hi : Function.Injective (fun v : ↥s => slot v.val (c v)) := by
      intro u v huv
      rcases sep u.val v.val (c u) (c v) huv with he | ⟨ha, he⟩
      · exact Subtype.ext he
      · exact (c.valid ha he).elim
    simpa using Fintype.card_le_of_injective _ hi
  specialize h _ G hc
  extract_lets B PB avgB at h
  have hB : B = {0, 8, 9} := by
    ext v
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, maxEccentricityVertices,
      Set.mem_ofPred_eq, G.eccent_eq_computable hc, G.ediam_eq_computable hc, Nat.cast_inj]
    revert v
    decide +kernel
  have havg : avgB = 95 / 27 := by
    unfold avgB PB
    rw [hB, ← Nat.cast_sum]
    simp_rw [dist_eq_computable]
    let P := (({0, 8, 9} : Finset (Fin 10)) ×ˢ Finset.univ).filter
      (fun p => 0 < G.computable_dist p.1 p.2)
    have hsum : ∑ p ∈ P, G.computable_dist p.1 p.2 = 95 := by decide +kernel
    have hcard : P.card = 27 := by decide +kernel
    rw [hsum, hcard]
    norm_num
  have hu := Int.ceil_le.mp (le_trans h (show (_ : ℤ) ≤ 7 by exact_mod_cast hb))
  rw [havg] at hu
  norm_num at hu

end WrittenOnTheWallII.GraphConjecture21
