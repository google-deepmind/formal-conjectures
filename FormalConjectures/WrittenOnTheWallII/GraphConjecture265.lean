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
# Written on the Wall II - Conjecture 265

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture265

open SimpleGraph

/-- The path $P_3$ with vertices `0 - 1 - 2`. -/
abbrev wowii265Counterexample : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j => i.val + 1 = j.val

instance : DecidableRel wowii265Counterexample.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)))

/-- The path $P_3$ is connected. -/
@[category test, AMS 5]
theorem wowii265Counterexample_connected : wowii265Counterexample.Connected := by
  have h : ∀ v : Fin 3, wowii265Counterexample.Reachable v 1 := by
    intro v; fin_cases v
    · exact Adj.reachable (by decide)
    · rfl
    · exact Adj.reachable (by decide)
  exact ⟨fun u v => (h u).trans (h v).symm⟩

/-- The path $P_3$ has minimum degree at most $3$. -/
@[category test, AMS 5]
theorem wowii265Counterexample_minDegree : wowii265Counterexample.minDegree ≤ 3 :=
  (minDegree_le_degree _ 0).trans (by decide)

/-- The path $P_3$ has total domination number at most $2$. -/
@[category test, AMS 5]
theorem wowii265Counterexample_totalDominationNumber :
    wowii265Counterexample.totalDominationNumber ≤ 2 := by
  refine Nat.sInf_le ⟨{0, 1}, ⟨fun v => ?_, by decide⟩⟩
  fin_cases v
  · exact ⟨1, by simp, by decide⟩
  · exact ⟨0, by simp, by decide⟩
  · exact ⟨1, by simp, by decide⟩

open scoped Classical in
/-- The periphery of $P_3$ is its two end vertices. -/
@[category test, AMS 5]
theorem wowii265Counterexample_periphery :
    (Finset.univ.filter fun v => v ∈ wowii265Counterexample.maxEccentricityVertices) = {0, 2} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, maxEccentricityVertices,
    Set.mem_ofPred_eq, eccent_eq_computable _ wowii265Counterexample_connected,
    ediam_eq_computable _ wowii265Counterexample_connected, Nat.cast_inj]
  fin_cases v <;> decide

open scoped Classical in
/--
WOWII [Conjecture 265](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ with $\delta(G) \le 3$,
$$\gamma_t(G) \ge \left\lfloor 2\, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rfloor,$$
where $\gamma_t(G)$ is the total domination number, $\delta(G)$ is the minimum degree, $B$ is the
periphery (the vertices of maximum eccentricity), and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the
average of the positive distances $\mathrm{dist}(b, v)$ with $b \in B$ and $v \in V$.

The claim is false already for the path $P_3$ (`wowii265Counterexample`): $\gamma_t(P_3) = 2$, while $B$ is the two end
vertices, $\mathrm{dist}_{\mathrm{avg}}(B, V) = 3/2$, and the right side is $3$.
-/
@[category research solved, AMS 5]
theorem conjecture265 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card α → G.minDegree ≤ 3 →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let P := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      ⌊2 * (∑ p ∈ P, (G.dist p.1 p.2 : ℝ)) / P.card⌋ ≤
        (G.totalDominationNumber : ℤ) := by
  intro h
  have h1 := h (Fin 3) wowii265Counterexample wowii265Counterexample_connected (by simp)
    wowii265Counterexample_minDegree
  simp only [wowii265Counterexample_periphery] at h1
  have hP : (({0, 2} : Finset (Fin 3)) ×ˢ Finset.univ).filter
      (fun p => 0 < wowii265Counterexample.dist p.1 p.2) = {(0, 1), (0, 2), (2, 0), (2, 1)} := by
    simp only [dist_eq_computable]; decide
  rw [hP] at h1
  have hs : ∑ p ∈ ({(0, 1), (0, 2), (2, 0), (2, 1)} : Finset (Fin 3 × Fin 3)),
      (wowii265Counterexample.dist p.1 p.2 : ℝ) = 6 := by
    simp only [dist_eq_computable]; norm_cast
  have hc : ({(0, 1), (0, 2), (2, 0), (2, 1)} : Finset (Fin 3 × Fin 3)).card = 4 := by decide
  rw [hs, hc] at h1
  norm_num at h1
  have h2 := wowii265Counterexample_totalDominationNumber
  omega

end WrittenOnTheWallII.GraphConjecture265
