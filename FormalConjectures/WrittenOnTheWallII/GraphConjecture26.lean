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
# Written on the Wall II - Conjecture 26

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture26

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 26](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$b(G) \ge \left\lceil 1 + \mathrm{dd}(G)^{1/4} \right\rceil,$$
where $b(G)$ is the order of a largest induced bipartite subgraph and $\mathrm{dd}(G)$ is the number
of distinct vertex degrees. The statement assumes two vertices, since $K_1$ gives $1 \ge 2$.

The claim is false. Take two cliques, on $A = \{0, \dots, 81\}$ and on $\{82, \dots, 162\}$, and
join $i \in A$ to $82 + j$ exactly when $j < i$. The vertex $i \in A$ has degree $81 + i$ and the
vertex $82 + j$ has degree $161 - j$, so $\mathrm{dd} = 82$ and the right side is
$\lceil 1 + 82^{1/4} \rceil = 5$. An induced bipartite subgraph has at most two vertices in each
clique, so $b = 4$.
-/
@[category research solved, AMS 5]
theorem conjecture26 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      ⌈1 + ((Finset.univ.image fun v => G.degree v).card : ℝ) ^ (1 / 4 : ℝ)⌉ ≤
        (G.largestInducedBipartiteSubgraphSize : ℤ) := by
  intro h
  -- In the complement of H, each side is a clique and (false, 0) is universal.
  let H := fromRel fun u v : Bool × Fin 82 => u.1 = false ∧ v.1 = true ∧ v.2 < u.2
  have hc : Hᶜ.Connected := by
    refine Hᶜ.connected_iff_exists_forall_reachable.mpr ⟨(false, 0), fun v => ?_⟩
    by_cases hv : (false, (0 : Fin 82)) = v
    · subst v
      exact .rfl
    · exact Adj.reachable ⟨hv, by simp [H]⟩
  have hd (i : Fin 82) : H.degree (false, i) = i.val := by
    have he : H.neighborFinset (false, i) = (Finset.Iio i).image (Prod.mk true) := by
      ext ⟨b, j⟩
      cases b <;> simp [H]
    rw [degree, he, Finset.card_image_of_injective _ (Prod.mk_right_injective true), Fin.card_Iio]
  have hcard : 82 ≤ (Finset.univ.image fun v => Hᶜ.degree v).card := by
    suffices (Finset.univ : Finset (Fin 82)).card ≤ _ by simpa using this
    refine Finset.card_le_card_of_injOn (fun i => Hᶜ.degree (false, i))
      (fun i _ => Finset.mem_image.mpr ⟨(false, i), Finset.mem_univ _, rfl⟩) ?_
    intro i _ j _ hij
    simp only [degree_compl, hd, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hij
    omega
  have hb : Hᶜ.largestInducedBipartiteSubgraphSize ≤ 4 := by
    apply csSup_le'
    rintro _ ⟨s, ⟨c⟩, rfl⟩
    -- The side and the color together determine each vertex.
    have hi : Function.Injective (fun v : ↥s => (v.val.1, c v)) := by
      intro u v huv
      obtain ⟨he, he'⟩ := Prod.mk.inj huv
      by_contra hne
      apply c.valid _ he'
      exact ⟨mt Subtype.ext hne, by cases hv : v.val.1 <;> simp [H, he, hv]⟩
    simpa using Fintype.card_le_of_injective _ hi
  have hu := Int.ceil_le.mp (le_trans (h _ Hᶜ hc) (show (_ : ℤ) ≤ 4 by exact_mod_cast hb))
  have hl : (3 : ℝ) < (82 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [one_div, Real.lt_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [Int.cast_ofNat] at hu
  apply hu.not_gt
  calc
    (4 : ℝ) = 1 + 3 := by norm_num
    _ < 1 + (82 : ℝ) ^ (1 / 4 : ℝ) := by gcongr
    _ ≤ _ := by gcongr; exact_mod_cast hcard

end WrittenOnTheWallII.GraphConjecture26
