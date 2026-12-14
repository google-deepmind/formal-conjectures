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
# Written on the Wall II - Conjecture 356

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) listed this conjecture as open, with an unreviewed proof
submitted on 4 December 2026. It is true: by Jordan's tree center theorem and an
ancestor-descendant double count on the one or two subtrees rooted at the center vertices,
$|C| \sum_{v \in P} \operatorname{dist}(v, L) \le$
$\lfloor (\operatorname{diam}(T) + 2) / 2 \rfloor |P|$,
while along any diameter path every vertex of a total dominating set dominates at most two
vertices, giving $\operatorname{diam}(T) + 1 \le 2 \gamma_t(T)$.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture356

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 356](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a tree $T$ on $n > 2$ vertices,
$$\gamma_t(T) \ge |C| \cdot \mathrm{dist}_{\mathrm{avg}}(L),$$
where $\gamma_t(T)$ is the total domination number, $C$ is the center of $T$, $L$ is the set of
leaves, and $\mathrm{dist}_{\mathrm{avg}}(L)$ is the average of the positive distances
$\mathrm{dist}(v, L)$ over the vertices $v$ of $T$.
-/
@[category research solved, AMS 5]
theorem conjecture356 (T : SimpleGraph α) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card α) :
    let L : Set α := {v | T.degree v = 1}
    let P := Finset.univ.filter fun v => 0 < distToSet T v L
    (T.center.ncard : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) / P.card ≤
      T.totalDominationNumber := by
  intro L P
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases Nat.eq_zero_or_pos P.card with hP0 | hPpos
  · simp [hP0]
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hPpos)]
    suffices h : T.center.ncard * ∑ v ∈ P, distToSet T v L ≤ T.totalDominationNumber * P.card by
      exact_mod_cast h
    have hP_eq : P = Finset.univ.filter fun v => T.degree v ≠ 1 := by
      obtain ⟨l₀, hl₀⟩ := hT.exists_vert_degree_one_of_nontrivial
      ext v
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold distToSet
      split_ifs with hne
      · constructor
        · intro hpos hdeg
          exact absurd hpos <| not_lt.mpr <| le_trans
            (Finset.min'_le _ (T.dist v v) (Finset.mem_image.mpr ⟨v, by simpa [L] using hdeg, rfl⟩))
            (by simp)
        · intro hdeg
          obtain ⟨l, hl, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image (T.dist v)))
          rw [← hmin]
          exact hT.connected.pos_dist_of_ne fun heq => hdeg (heq ▸ by simpa [L] using hl)
      · exact absurd ⟨l₀, by simpa [L] using hl₀⟩ hne
    rw [hP_eq]
    have h1 := hT.center_ncard_mul_sum_distToSet_leaves_le
    have h2 : (T.diam + 2) / 2 ≤ T.totalDominationNumber := by
      have := hT.diam_add_one_le_two_mul_totalDominationNumber; omega
    exact h1.trans (Nat.mul_le_mul_right _ h2)

end WrittenOnTheWallII.GraphConjecture356
