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
# The Favaron–Genest–Kouider conjecture

*References:*
* [FGK10] O. Favaron, F. Genest and M. Kouider, *Regular path decompositions of odd
  regular graphs*, J. Graph Theory 63 (2010), 114–128.
* [Ko57] A. Kotzig, *Aus der Theorie der endlichen regulären Graphen dritten und vierten
  Grades*, Časopis Pěst. Mat. 82 (1957), 76–92.
* [BMW15] F. Botler, G. O. Mota and Y. Wakabayashi, *Decompositions of triangle-free
  5-regular graphs into paths of length five*, Discrete Math. 338 (2015), 1845–1855.
* [CFHZ24] Y. Chu, G. Fan, M. Hong and C. Zhou, *Path decompositions of 5-regular graphs*,
  Sci. Sin. Math. (2024).

Kotzig proved that a cubic graph decomposes into paths of length $3$ if and only if it
has a perfect matching. Favaron, Genest and Kouider conjectured that every
$(2k+1)$-regular graph with a perfect matching decomposes into paths of length
$2k+1$. The case $k = 1$ is Kotzig's theorem. Later results cover only special
classes, including triangle-free $5$-regular graphs and $5$-regular graphs in which
no triangle shares an edge with a $4$-cycle. The general conjecture remains open.
-/

@[expose] public section

open SimpleGraph

namespace FavaronGenestKouiderConjecture

variable {V : Type*}

/-- A finite graph is $d$-regular when every vertex has degree $d$. -/
def IsRegular [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  G.IsRegularOfDegree d

/-- A perfect matching is a spanning $1$-regular subgraph. -/
def HasPerfectMatching (G : SimpleGraph V) : Prop :=
  ∃ M : G.Subgraph, M.IsPerfectMatching

/-- The edge set of `G` decomposes into paths of length `ℓ` when there is a finite
family of paths of length `ℓ` whose edge sets partition the edges of `G`. -/
def HasPathDecomposition [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∃ (n : ℕ) (start finish : Fin n → V) (walk : ∀ i, G.Walk (start i) (finish i)),
    (∀ i, (walk i).IsPath ∧ (walk i).length = ℓ) ∧
      ∀ e, e ∈ G.edgeSet ↔ ∃! i, e ∈ (walk i).edges

/--
**The Favaron–Genest–Kouider conjecture (2010).**

Every $(2k+1)$-regular graph that contains a perfect matching admits a decomposition
of its edge set into paths of length $2k+1$.

*References:* [FGK10], [Ko57], [BMW15], [CFHZ24]. The case $k = 1$ is Kotzig's theorem.
-/
@[category research open, AMS 5]
theorem favaron_genest_kouider_conjecture :
    ∀ (k : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      IsRegular G (2 * k + 1) → HasPerfectMatching G →
        HasPathDecomposition G (2 * k + 1) := by
  sorry

/-- $K_2$ is $1$-regular. -/
@[category test, AMS 5]
theorem isRegular_completeGraph_two : IsRegular (⊤ : SimpleGraph (Fin 2)) 1 := by
  intro v
  exact (IsRegularOfDegree.top (V := Fin 2)).degree_eq v |>.trans (by decide)

/-- $K_4$ is $3$-regular. -/
@[category test, AMS 5]
theorem isRegular_completeGraph_four : IsRegular (⊤ : SimpleGraph (Fin 4)) 3 := by
  intro v
  exact (IsRegularOfDegree.top (V := Fin 4)).degree_eq v |>.trans (by decide)

/-- The unique edge of $K_2$ is a perfect matching. -/
@[category test, AMS 5]
theorem hasPerfectMatching_completeGraph_two :
    HasPerfectMatching (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨⊤, ?_, fun _ => trivial⟩
  intro v _
  refine ⟨1 - v, ?_, ?_⟩
  · fin_cases v <;> simp [Subgraph.top_adj]
  · intro w hw
    fin_cases v <;> fin_cases w <;> simp_all [Subgraph.top_adj]

/-- $K_2$ decomposes into one path of length $1$. -/
@[category test, AMS 5]
theorem hasPathDecomposition_completeGraph_two :
    HasPathDecomposition (⊤ : SimpleGraph (Fin 2)) 1 := by
  let walk : ∀ _ : Fin 1, (⊤ : SimpleGraph (Fin 2)).Walk 0 1 :=
    fun _ => Walk.cons (by decide) Walk.nil
  refine ⟨1, fun _ => 0, fun _ => 1, walk, ?_, ?_⟩
  · intro i
    constructor
    · simp [walk, Walk.isPath_def]
    · simp [walk]
  · intro e
    constructor
    · intro he
      refine ⟨0, ?_, fun i _ => Subsingleton.elim i 0⟩
      revert e he
      decide
    · rintro ⟨i, hi, _⟩
      exact (walk i).edges_subset_edgeSet hi

/-- The path $0{-}1{-}2{-}3$ in $K_4$. -/
def kFourPathA : (⊤ : SimpleGraph (Fin 4)).Walk 0 3 :=
  Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 0 1 by decide)
    (Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 1 2 by decide)
      (Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 2 3 by decide) Walk.nil))

/-- The path $2{-}0{-}3{-}1$ in $K_4$. -/
def kFourPathB : (⊤ : SimpleGraph (Fin 4)).Walk 2 1 :=
  Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 2 0 by decide)
    (Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 0 3 by decide)
      (Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 3 1 by decide) Walk.nil))

@[category API, AMS 5]
lemma kFourPathA_isPath : kFourPathA.IsPath := by
  simp [kFourPathA, Walk.isPath_def]

@[category API, AMS 5]
lemma kFourPathB_isPath : kFourPathB.IsPath := by
  simp [kFourPathB, Walk.isPath_def]

@[category API, AMS 5]
lemma kFourPathA_length : kFourPathA.length = 3 := by
  simp [kFourPathA]

@[category API, AMS 5]
lemma kFourPathB_length : kFourPathB.length = 3 := by
  simp [kFourPathB]

/-- $K_4$ decomposes into two paths of length $3$. -/
@[category test, AMS 5]
theorem hasPathDecomposition_completeGraph_four :
    HasPathDecomposition (⊤ : SimpleGraph (Fin 4)) 3 := by
  let start : Fin 2 → Fin 4 := ![0, 2]
  let finish : Fin 2 → Fin 4 := ![3, 1]
  let walk : ∀ i : Fin 2, (⊤ : SimpleGraph (Fin 4)).Walk (start i) (finish i) := fun i =>
    if hi : i = 0 then by
      subst hi
      exact kFourPathA
    else by
      have : i = 1 := Fin.eq_one_of_ne_zero i hi
      subst this
      exact kFourPathB
  refine ⟨2, start, finish, walk, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨kFourPathA_isPath, kFourPathA_length⟩
    · exact ⟨kFourPathB_isPath, kFourPathB_length⟩
  · intro e
    constructor
    · intro he
      have hA : e ∈ kFourPathA.edges ∨ e ∈ kFourPathB.edges := by
        revert e he
        decide +kernel
      rcases hA with hA | hB
      · refine ⟨0, ?_, ?_⟩
        · change e ∈ kFourPathA.edges
          exact hA
        · intro j hj
          fin_cases j
          · rfl
          · have hnot : e ∉ kFourPathB.edges := by
              revert e hA
              decide +kernel
            exact (hnot (by
              change e ∈ kFourPathB.edges at hj
              exact hj)).elim
      · refine ⟨1, ?_, ?_⟩
        · change e ∈ kFourPathB.edges
          exact hB
        · intro j hj
          fin_cases j
          · have hnot : e ∉ kFourPathA.edges := by
              revert e hB
              decide +kernel
            exact (hnot (by
              change e ∈ kFourPathA.edges at hj
              exact hj)).elim
          · rfl
    · rintro ⟨i, hi, _⟩
      exact (walk i).edges_subset_edgeSet hi

end FavaronGenestKouiderConjecture
