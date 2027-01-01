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
# Written on the Wall II - Conjecture 22

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture22

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 22](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil \ge
\left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(V) \right\rceil,$$
where $B$ is the periphery (the vertices of largest eccentricity) and
$\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive distances $d(b, v)$ over ordered
pairs with $b \in B$, and $\mathrm{dist}_{\mathrm{avg}}(V)$ is the average distance between two
distinct vertices. The register writes the first term as $\mathrm{dist}(B, V)$ and links it to the
definition of $\mathrm{dist}_{\mathrm{avg}}(B, V)$.

The claim is false. Take the vertices $0, \dots, 41$. The vertices $2, \dots, 6$ form a clique, $0$
is adjacent to $2, \dots, 6$, and $1$ is adjacent to $7, \dots, 11$. For $0 \le j \le 29$ and
$i = j \bmod 5$, the vertex $12 + j$ is adjacent to $2 + i$ and $7 + i$. Here $B = \{0, 1\}$,
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 84/41$ and $\mathrm{dist}_{\mathrm{avg}}(V) = 718/287$, so the
left side is $5$ and the right side is $6$. If the pair $\{0, 1\}$ counts once, the average from $B$
is $164/81$ and the left side is still $5$.
-/
@[category research solved, AMS 5]
theorem conjecture22 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉ := by
  intro h
  -- Distances in the graph described above, with the smaller vertex listed first.
  let f (i j : ℕ) :=
    if i = j then 0 else if i < 2 then
      if j < 2 then 4 else if 12 ≤ j then 2 else if (j - 2) / 5 = i then 1 else 3
    else if j < 7 then 1 else if 12 ≤ i then (if i % 5 = j % 5 then 2 else 3)
    else if j < 12 then (if 7 ≤ i ∨ i % 5 = j % 5 then 2 else 3)
    else if i % 5 = j % 5 then 1 else if i < 7 then 2 else 3
  let d (u v : Fin 42) := f (min u.val v.val) (max u.val v.val)
  let G := fromRel fun u v => d u v = 1
  -- A step toward the target reduces d by one, and no edge can reduce it by more.
  have diag : ∀ u, d u u = 0 := by decide +kernel
  have step : ∀ u v, u = v ∨ ∃ w, G.Adj u w ∧ d u v = 1 + d w v := by decide +kernel
  have lip : ∀ u w, G.Adj u w → ∀ v, d u v ≤ 1 + d w v := by decide +kernel
  have hd (u v) : G.edist u v = ↑(d u v) := by
    apply le_antisymm
    · induction u using WellFounded.induction (measure fun x => d x v).wf with
      | h u ih =>
        rcases step u v with rfl | ⟨w, hw, he⟩
        · simp
        rw [he, Nat.cast_add, Nat.cast_one]
        exact G.edist_triangle.trans (add_le_add (edist_eq_one_iff_adj.mpr hw).le
          (ih w (show d w v < d u v by omega)))
    · refine le_iInf fun p => ENat.natCast_le_natCast.mpr ?_
      induction p with
      | nil => simp [diag]
      | cons a p ih => simpa [add_comm] using (lip _ _ a _).trans (Nat.add_le_add_left ih 1)
  have hc : G.Connected := ⟨fun u v => reachable_of_edist_ne_top (by simp [hd])⟩
  have hd' (u v) : G.computable_dist u v = d u v := by
    simp [← dist_eq_computable, SimpleGraph.dist, hd]
  -- Count positive ordered pairs from the two peripheral vertices.
  let P := (({0, 1} : Finset (Fin 42)) ×ˢ Finset.univ).filter fun p => 0 < d p.1 p.2
  have hs : (∑ u, ∑ v, d u v) = 4308 := by decide +kernel
  have hp : (∑ p ∈ P, d p.1 p.2) = 168 := by decide +kernel
  have hn : P.card = 82 := by decide +kernel
  have hb : (Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices) =
      ({0, 1} : Finset (Fin 42)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, maxEccentricityVertices,
      Set.mem_ofPred_eq, eccent_eq_computable G hc, ediam_eq_computable G hc,
      Nat.cast_inj, computable_eccent, computable_ediam, hd', Finset.mem_insert,
      Finset.mem_singleton]
    revert v
    decide +kernel
  specialize h (Fin 42) G hc
  simp only [hb, averageDistance, Fintype.card_fin, dist_eq_computable, hd', ← Nat.cast_sum] at h
  rw [hs, hp, hn] at h
  norm_num at h

end WrittenOnTheWallII.GraphConjecture22
