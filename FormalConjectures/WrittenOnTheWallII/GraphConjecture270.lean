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
# Written on the Wall II - Conjecture 270

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture270

open SimpleGraph

/-- The star $K_{1,5}$ with centre `0`. -/
abbrev wowii270Counterexample : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun i _ => i = 0

instance : DecidableRel wowii270Counterexample.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0)))

/-- The star $K_{1,5}$ is connected. -/
@[category test, AMS 5]
theorem wowii270Counterexample_connected : wowii270Counterexample.Connected := by
  have h : ∀ v : Fin 6, wowii270Counterexample.Reachable v 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv; rfl
    · exact Adj.reachable ⟨hv, Or.inr rfl⟩
  exact ⟨fun u v => (h u).trans (h v).symm⟩

/-- The star $K_{1,5}$ has minimum degree at most $3$. -/
@[category test, AMS 5]
theorem wowii270Counterexample_minDegree : wowii270Counterexample.minDegree ≤ 3 :=
  (minDegree_le_degree _ 1).trans (by decide)

/-- In $K_{1,5}$, the five leaves are the vertices where $\mathrm{even}(v)$ is largest. -/
@[category test, AMS 5]
theorem wowii270Counterexample_card_S :
    (Finset.univ.filter fun v =>
      ∀ w, distEven wowii270Counterexample w ≤ distEven wowii270Counterexample v).card = 5 := by
  simp only [distEven, dist_eq_computable]
  decide

/-- The star $K_{1,5}$ has total domination number at most $2$. -/
@[category test, AMS 5]
theorem wowii270Counterexample_totalDominationNumber :
    wowii270Counterexample.totalDominationNumber ≤ 2 := by
  refine Nat.sInf_le ⟨{0, 1}, ⟨fun v => ?_, by decide⟩⟩
  by_cases hv : v = 0
  · subst hv; exact ⟨1, by simp, by decide⟩
  · exact ⟨0, by simp, hv, Or.inr rfl⟩

/--
WOWII [Conjecture 270](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ with $\delta(G) \le 3$,
$$\gamma_t(G) \ge \frac{|S|}{2},$$
where $\gamma_t(G)$ is the total domination number, $\delta(G)$ is the minimum degree,
$\mathrm{even}(v)$ is the number of vertices at even distance from $v$ (including $v$), and $S$ is
the set of vertices $v$ at which $\mathrm{even}(v)$ is largest.

The claim is false for the star $K_{1,5}$ (`wowii270Counterexample`): $\gamma_t(K_{1,5}) = 2$, while each leaf has
$\mathrm{even} = 5$ and the centre has $\mathrm{even} = 1$, so $|S| / 2 = 5/2$.
-/
@[category research solved, AMS 5]
theorem conjecture270 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card α → G.minDegree ≤ 3 →
      let S := Finset.univ.filter fun v => ∀ w, distEven G w ≤ distEven G v
      (S.card : ℝ) / 2 ≤ G.totalDominationNumber := by
  intro h
  have h1 := h (Fin 6) wowii270Counterexample wowii270Counterexample_connected (by simp)
    wowii270Counterexample_minDegree
  have h3 : (5 : ℝ) / 2 ≤ wowii270Counterexample.totalDominationNumber := by
    convert h1 using 3
    norm_cast
    convert wowii270Counterexample_card_S.symm
  have h2 : (wowii270Counterexample.totalDominationNumber : ℝ) ≤ 2 := by
    exact_mod_cast wowii270Counterexample_totalDominationNumber
  linarith

end WrittenOnTheWallII.GraphConjecture270
