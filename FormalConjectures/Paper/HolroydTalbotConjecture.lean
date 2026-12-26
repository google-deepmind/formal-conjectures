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
# The Holroyd–Talbot conjecture (2005)

*References:*
* [HT05] Holroyd, F. and Talbot, J. (2005). "Graphs with the Erdős–Ko–Rado property."
  *Discrete Mathematics* 293, pp. 165--176.
* [EKR61] Erdős, P., Ko, C. and Rado, R. (1961). "Intersection theorems for systems of finite
  sets." *Quart. J. Math. Oxford Ser. (2)* 12, pp. 313--320.
* [Hu26] Hurlbert, G. (2026). "A Survey of the Holroyd–Talbot Conjecture."
  [arXiv:2501.16144](https://arxiv.org/abs/2501.16144)
-/

@[expose] public section

open SimpleGraph Finset

namespace HolroydTalbotConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `F` is a family of **independent `r`-sets** of `G` if every member of `F` is an independent
set of `G` of cardinality `r`. -/
def IsIndepRFamily (G : SimpleGraph V) (r : ℕ) (F : Finset (Finset V)) : Prop :=
  ∀ A ∈ F, G.IsIndepSet (A : Set V) ∧ A.card = r

open Classical in
/-- The **star** of independent `r`-sets of `G` centered at a vertex `v`: all independent sets
of `G` of cardinality `r` that contain `v`. -/
noncomputable def starFamily (G : SimpleGraph V) (r : ℕ) (v : V) : Finset (Finset V) :=
  (Finset.univ.powersetCard r).filter fun A => v ∈ A ∧ G.IsIndepSet (A : Set V)

/-- A graph `G` is **`r`-EKR** (has the Erdős–Ko–Rado property at level `r`) if some star of
independent `r`-sets has maximum cardinality among all intersecting families of independent
`r`-sets of `G`. -/
def IsEKR (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ v : V, ∀ F : Finset (Finset V),
    IsIndepRFamily G r F → (F : Set (Finset V)).Intersecting → F.card ≤ (starFamily G r v).card

/-- A graph `G` is **strictly `r`-EKR** if it is `r`-EKR and every maximum-cardinality
intersecting family of independent `r`-sets of `G` is a star. -/
def IsStrictlyEKR (G : SimpleGraph V) (r : ℕ) : Prop :=
  IsEKR G r ∧ ∀ F : Finset (Finset V),
    IsIndepRFamily G r F → (F : Set (Finset V)).Intersecting →
      (∀ F' : Finset (Finset V),
        IsIndepRFamily G r F' → (F' : Set (Finset V)).Intersecting → F'.card ≤ F.card) →
      ∃ v : V, F = starFamily G r v

/--
**The Holroyd–Talbot conjecture (2005).**

Let $G$ be a finite simple graph and let $\mu(G)$ denote the minimum size of a maximal
independent set of $G$ (equivalently, the independent domination number `G.indepDominationNumber`).
For every integer $r$ with $1 \le r \le \mu(G)/2$, the graph $G$ is $r$-EKR: there exists a
vertex $v$ whose star of independent $r$-sets has maximum cardinality among all intersecting
families of independent $r$-sets of $G$.

When $G$ is the edgeless graph on $n$ vertices, $\mu(G) = n$ and this recovers the classical
Erdős–Ko–Rado theorem [EKR61].

*References:* [HT05], [Hu26] (Conjecture 2).
-/
@[category research open, AMS 5]
theorem holroyd_talbot_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ),
      1 ≤ r → 2 * r ≤ G.indepDominationNumber → IsEKR G r := by
  sorry

/--
**The strict Holroyd–Talbot conjecture (2005).**

For every finite simple graph $G$ and every integer $r$ with $1 < r$ and $2r < \mu(G)$, the graph
$G$ is strictly $r$-EKR: every maximum-cardinality intersecting family of independent $r$-sets of
$G$ is a star.

*References:* [HT05], [Hu26] (Conjecture 2).
-/
@[category research open, AMS 5]
theorem holroyd_talbot_conjecture.strict :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ),
      1 < r → 2 * r < G.indepDominationNumber → IsStrictlyEKR G r := by
  sorry

/-- Every star `starFamily G r v` is a family of independent `r`-sets of `G`. -/
@[category API, AMS 5]
lemma starFamily_isIndepRFamily (G : SimpleGraph V) (r : ℕ) (v : V) :
    IsIndepRFamily G r (starFamily G r v) := by
  classical
  intro A hA
  simp only [starFamily, mem_filter, mem_powersetCard] at hA
  exact ⟨hA.2.2, hA.1.2⟩

/-- Every star `starFamily G r v` is an intersecting family. -/
@[category API, AMS 5]
lemma starFamily_isIntersecting (G : SimpleGraph V) (r : ℕ) (v : V) :
    ((starFamily G r v : Finset (Finset V)) : Set (Finset V)).Intersecting := by
  classical
  intro A hA B hB hdisj
  simp only [mem_coe, starFamily, mem_filter] at hA hB
  exact Finset.disjoint_left.mp hdisj hA.2.1 hB.2.1

/-- Every nonempty finite graph is `1`-EKR, confirming the `r = 1` base case of the
Holroyd–Talbot conjecture. -/
@[category test, AMS 5]
theorem isEKR_one [Nonempty V] (G : SimpleGraph V) : IsEKR G 1 := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨v, fun F hF hInt => ?_⟩
  have hv_mem : ({v} : Finset V) ∈ starFamily G 1 v := by
    simp [starFamily, SimpleGraph.IsIndepSet]
  have hstar : 1 ≤ (starFamily G 1 v).card := Finset.one_le_card.mpr ⟨{v}, hv_mem⟩
  have hF_le : F.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun A hA B hB => ?_
    have hnd : ¬ Disjoint A B := hInt hA hB
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hxA, hxB⟩ := hnd
    have hA1 := (hF A hA).2
    have hB1 := (hF B hB).2
    rw [Finset.card_eq_one] at hA1 hB1
    obtain ⟨a, rfl⟩ := hA1
    obtain ⟨b, rfl⟩ := hB1
    simp only [mem_singleton] at hxA hxB
    rw [← hxA, hxB]
  exact hF_le.trans hstar

end HolroydTalbotConjecture
