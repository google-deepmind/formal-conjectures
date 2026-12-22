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

/-- A finite set of vertices `S` is a **maximal independent set** of `G` if it is independent
and no strictly larger finite set of vertices is independent. -/
def IsMaximalIndepSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  G.IsIndepSet (S : Set V) ∧ ∀ T : Finset V, G.IsIndepSet (T : Set V) → S ⊆ T → T = S

/-- The **minimum size of a maximal independent set** `μ(G)` (also called the independent
domination number `i(G)`). -/
noncomputable def minMaximalIndepSize (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsMaximalIndepSet G S ∧ S.card = k}

/-- A family `F` of finite sets is **intersecting** if every two members of `F` share at least
one element. -/
def IsIntersecting (F : Finset (Finset V)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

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
    IsIndepRFamily G r F → IsIntersecting F → F.card ≤ (starFamily G r v).card

/--
**The Holroyd–Talbot conjecture (2005).**

Let $G$ be a finite simple graph and let $\mu(G)$ denote the minimum size of a maximal
independent set of $G$. For every integer $r$ with $1 \le r \le \mu(G)/2$, the graph $G$ is
$r$-EKR: there exists a vertex $v$ whose star of independent $r$-sets has maximum cardinality
among all intersecting families of independent $r$-sets of $G$.

When $G$ is the edgeless graph on $n$ vertices, $\mu(G) = n$ and this recovers the classical
Erdős–Ko–Rado theorem [EKR61].

*References:* [HT05], [Hu26].
-/
@[category research open, AMS 5]
theorem holroyd_talbot_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ),
      1 ≤ r → 2 * r ≤ minMaximalIndepSize G → IsEKR G r := by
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
    IsIntersecting (starFamily G r v) := by
  classical
  intro A hA B hB
  simp only [starFamily, mem_filter] at hA hB
  exact ⟨v, mem_inter.mpr ⟨hA.2.1, hB.2.1⟩⟩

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
    obtain ⟨x, hx⟩ := hInt A hA B hB
    rw [mem_inter] at hx
    have hA1 := (hF A hA).2
    have hB1 := (hF B hB).2
    rw [Finset.card_eq_one] at hA1 hB1
    obtain ⟨a, rfl⟩ := hA1
    obtain ⟨b, rfl⟩ := hB1
    simp only [mem_singleton] at hx
    rw [← hx.1, hx.2]
  exact hF_le.trans hstar

omit [DecidableEq V] in
/-- For the edgeless graph on `V`, the only maximal independent set is `Finset.univ`, so
`μ(⊥) = |V|`. -/
@[category test, AMS 5]
theorem minMaximalIndepSize_bot :
    minMaximalIndepSize (⊥ : SimpleGraph V) = Fintype.card V := by
  have hset : {k : ℕ | ∃ S : Finset V, IsMaximalIndepSet (⊥ : SimpleGraph V) S ∧ S.card = k} =
      {Fintype.card V} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, ⟨_, hmax⟩, rfl⟩
      have huniv : (⊥ : SimpleGraph V).IsIndepSet ((Finset.univ : Finset V) : Set V) := by
        intro x _ y _ _
        simp
      have hEq : Finset.univ = S := hmax Finset.univ huniv (Finset.subset_univ S)
      rw [← hEq, Finset.card_univ]
    · rintro rfl
      refine ⟨Finset.univ, ⟨?_, fun T _ hsub => Finset.Subset.antisymm (Finset.subset_univ T) hsub⟩,
        Finset.card_univ⟩
      intro x _ y _ _
      simp
  rw [minMaximalIndepSize, hset, csInf_singleton]

omit [Fintype V] [DecidableEq V] in
/-- For the complete graph on a nonempty finite vertex set `V`, every maximal independent set
is a singleton, so `μ(⊤) = 1`. -/
@[category test, AMS 5]
theorem minMaximalIndepSize_top [Nonempty V] :
    minMaximalIndepSize (⊤ : SimpleGraph V) = 1 := by
  have hset : {k : ℕ | ∃ S : Finset V, IsMaximalIndepSet (⊤ : SimpleGraph V) S ∧ S.card = k} =
      {1} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, ⟨hInd, hmax⟩, rfl⟩
      have hle : S.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        by_contra hab
        exact hInd ha hb hab hab
      have hne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        obtain ⟨v⟩ := ‹Nonempty V›
        have hEq := hmax {v} (by simp [SimpleGraph.IsIndepSet]) (Finset.empty_subset _)
        exact Finset.singleton_ne_empty v hEq
      have hge : 1 ≤ S.card := Finset.one_le_card.mpr hne
      omega
    · rintro rfl
      obtain ⟨v⟩ := ‹Nonempty V›
      refine ⟨{v}, ⟨by simp [SimpleGraph.IsIndepSet], fun T hT hsub => ?_⟩,
        Finset.card_singleton v⟩
      refine Finset.Subset.antisymm (fun x hx => ?_) hsub
      rw [Finset.mem_singleton]
      by_contra hxv
      have hvT : v ∈ T := hsub (Finset.mem_singleton_self v)
      exact hT hx hvT hxv hxv
  rw [minMaximalIndepSize, hset, csInf_singleton]

end HolroydTalbotConjecture
