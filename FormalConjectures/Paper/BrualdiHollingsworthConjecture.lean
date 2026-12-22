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
# The Brualdi–Hollingsworth conjecture

*References:*
- [BH96] R. A. Brualdi and S. Hollingsworth, *Multicolored trees in complete graphs*,
  J. Combin. Theory Ser. B **68** (1996), no. 2, 310–313.
  [doi:10.1006/jctb.1996.0072](https://doi.org/10.1006/jctb.1996.0072)
- [KMV00] J. Krussel, S. Marshall, and H. Verrall, *Spanning trees orthogonal to
  one-factorizations of $K_{2n}$*, Ars Combin. **57** (2000), 77–82.
- [PS19] A. Pokrovskiy and B. Sudakov, *Linearly many rainbow trees in properly edge-coloured
  complete graphs*, J. Combin. Theory Ser. B **132** (2019), 134–156.
-/

@[expose] public section

open SimpleGraph

namespace BrualdiHollingsworthConjecture

/--
An edge-coloring `c : Sym2 V → C` of a simple graph `G` is **proper** if any two distinct
edges incident to a common vertex receive distinct colors.
-/
def IsProperEdgeColoring {V C : Type*} (G : SimpleGraph V) (c : Sym2 V → C) : Prop :=
  ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)

/--
A simple graph `H` is **rainbow** with respect to an edge-coloring `c : Sym2 V → C` if distinct
edges of `H` receive distinct colors.
-/
def IsRainbow {V C : Type*} (H : SimpleGraph V) (c : Sym2 V → C) : Prop :=
  Set.InjOn c H.edgeSet

/--
A family `T : Fin m → SimpleGraph (Fin (2 * m))` is a **rainbow spanning tree partition** of
`K_{2m}` with respect to a `(2m - 1)`-edge-coloring `c` if each `T i` is a rainbow spanning
tree and their edge sets partition the edge set of `K_{2m}`.
-/
def IsRainbowSpanningTreePartition (m : ℕ) (c : Sym2 (Fin (2 * m)) → Fin (2 * m - 1))
    (T : Fin m → SimpleGraph (Fin (2 * m))) : Prop :=
  (∀ i, (T i).IsTree) ∧
  (∀ i, IsRainbow (T i) c) ∧
  (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * m))).edgeSet, ∃! i, e ∈ (T i).edgeSet)

/--
**The Brualdi–Hollingsworth conjecture (1996).**

For every integer $m \ge 3$, in any proper $(2m - 1)$-edge-coloring (equivalently, any
1-factorization) of the complete graph $K_{2m}$, the edge set of $K_{2m}$ can be partitioned
into $m$ edge-disjoint rainbow spanning trees.

*Reference:* [BH96].
-/
@[category research open, AMS 5]
theorem brualdi_hollingsworth_conjecture :
    ∀ m : ℕ, 3 ≤ m →
      ∀ c : Sym2 (Fin (2 * m)) → Fin (2 * m - 1),
        IsProperEdgeColoring (⊤ : SimpleGraph (Fin (2 * m))) c →
        ∃ T : Fin m → SimpleGraph (Fin (2 * m)),
          IsRainbowSpanningTreePartition m c T := by
  sorry

/--
**Brualdi–Hollingsworth (1996) partial result:** For every $m \ge 3$, any proper
$(2m - 1)$-edge-coloring of $K_{2m}$ contains at least two edge-disjoint rainbow spanning trees.

*Reference:* [BH96, Theorem 2].
-/
@[category research solved, AMS 5]
theorem brualdi_hollingsworth_conjecture.variants.two_disjoint :
    ∀ m : ℕ, 3 ≤ m →
      ∀ c : Sym2 (Fin (2 * m)) → Fin (2 * m - 1),
        IsProperEdgeColoring (⊤ : SimpleGraph (Fin (2 * m))) c →
        ∃ T₁ T₂ : SimpleGraph (Fin (2 * m)),
          T₁.IsTree ∧ T₂.IsTree ∧
          IsRainbow T₁ c ∧ IsRainbow T₂ c ∧
          Disjoint T₁.edgeSet T₂.edgeSet := by
  sorry

/-- The edgeless graph is trivially rainbow under any edge-coloring. -/
@[category API, AMS 5]
theorem isRainbow_bot {V C : Type*} (c : Sym2 V → C) :
    IsRainbow (⊥ : SimpleGraph V) c := by
  intro e he
  simp at he

/--
For $m = 1$ ($K_2$), every proper $1$-edge-coloring admits a trivial rainbow spanning tree
partition consisting of $K_2$ itself.
-/
@[category test, AMS 5]
theorem exists_rainbowSpanningTreePartition_one (c : Sym2 (Fin 2) → Fin 1) :
    ∃ T : Fin 1 → SimpleGraph (Fin 2), IsRainbowSpanningTreePartition 1 c T := by
  refine ⟨fun _ => ⊤, ?_, ?_, ?_⟩
  · intro _
    refine ⟨?_, ?_⟩
    · refine ⟨fun u v => ?_⟩
      by_cases h : u = v
      · subst h; exact Reachable.refl _
      · exact Adj.reachable h
    · intro u p hp
      have hlen : 3 ≤ p.length := hp.three_le_length
      have hnd : p.support.tail.Nodup := hp.support_nodup
      have hcard : p.support.tail.length ≤ 2 := by
        have hsub : p.support.tail.toFinset ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnd] at this
        simpa using this
      have : p.support.tail.length = p.length := by simp
      omega
  · intro _ e₁ he₁ e₂ he₂ _
    have h1 : e₁ = s((0 : Fin 2), (1 : Fin 2)) := by
      rcases e₁ with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    have h2 : e₂ = s((0 : Fin 2), (1 : Fin 2)) := by
      rcases e₂ with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    exact h1.trans h2.symm
  · intro e he
    exact ⟨0, he, fun i _ => Subsingleton.elim i 0⟩

/--
The standard 1-factorization of $K_4$ into 3 perfect matchings:
color 0 = `{01, 23}`, color 1 = `{02, 13}`, color 2 = `{03, 12}`.
-/
def k4Color : Sym2 (Fin 4) → Fin 3 :=
  Sym2.lift ⟨fun a b =>
    if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
    else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
    else 2,
    by intro a b; fin_cases a <;> fin_cases b <;> decide⟩

/-- The standard 1-factorization of $K_4$ is a proper $3$-edge-coloring. -/
@[category test, AMS 5]
theorem isProperEdgeColoring_k4Color :
    IsProperEdgeColoring (⊤ : SimpleGraph (Fin 4)) k4Color := by
  intro u v w huv huw hvw
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [k4Color]

/--
The exception $m = 2$: the standard proper $3$-edge-coloring of $K_4$ admits **no** partition
into two rainbow spanning trees (every rainbow $3$-edge subgraph of $K_4$ is either a triangle
or a star $K_{1,3}$, whose complement is a triangle). This shows the hypothesis $3 \le m$ in the
Brualdi–Hollingsworth conjecture is necessary.
-/
@[category test, AMS 5]
theorem not_exists_rainbowSpanningTreePartition_two :
    ¬ ∃ T : Fin 2 → SimpleGraph (Fin 4), IsRainbowSpanningTreePartition 2 k4Color T := by
  rintro ⟨T, htree, hrain, hpart⟩
  -- For each color, T 0 and T 1 must split the two edges of that color.
  have hsplit : ∀ e₁ e₂ : Sym2 (Fin 4),
      e₁ ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet →
      e₂ ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet →
      e₁ ≠ e₂ → k4Color e₁ = k4Color e₂ →
      (e₁ ∈ (T 0).edgeSet ∧ e₂ ∈ (T 1).edgeSet) ∨
      (e₁ ∈ (T 1).edgeSet ∧ e₂ ∈ (T 0).edgeSet) := by
    intro e₁ e₂ he₁ he₂ hne hcol
    obtain ⟨i₁, hi₁, _⟩ := hpart e₁ he₁
    obtain ⟨i₂, hi₂, _⟩ := hpart e₂ he₂
    have hne_i : i₁ ≠ i₂ := by
      intro heq
      subst heq
      exact hne (hrain i₁ hi₁ hi₂ hcol)
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  -- Helper: a triangle in T i contradicts acyclicity of T i.
  have no_tri : ∀ (i : Fin 2) (a b c : Fin 4),
      (T i).Adj a b → (T i).Adj b c → (T i).Adj c a → False := by
    intro i a b c hab hbc hca
    have hne_ab : a ≠ b := hab.ne
    have hne_bc : b ≠ c := hbc.ne
    have hne_ca : c ≠ a := hca.ne
    let w : (T i).Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
    have hcyc : w.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · simp [w]
        tauto
      · simp [w]
      · simp [w, hne_ab.symm, hne_bc, hne_ca]
    exact (htree i).isAcyclic w hcyc
  -- Apply hsplit to the three color classes: {01, 23}, {02, 13}, {03, 12}.
  have hc0 := hsplit s(0, 1) s(2, 3) (by decide) (by decide) (by decide) (by decide)
  have hc1 := hsplit s(0, 2) s(1, 3) (by decide) (by decide) (by decide) (by decide)
  have hc2 := hsplit s(0, 3) s(1, 2) (by decide) (by decide) (by decide) (by decide)
  simp only [mem_edgeSet] at hc0 hc1 hc2
  rcases hc0 with ⟨h01, h23⟩ | ⟨h01, h23⟩ <;>
  rcases hc1 with ⟨h02, h13⟩ | ⟨h02, h13⟩ <;>
  rcases hc2 with ⟨h03, h12⟩ | ⟨h03, h12⟩
  · exact no_tri 1 1 2 3 h12 h23 h13.symm
  · exact no_tri 0 0 1 2 h01 h12 h02.symm
  · exact no_tri 0 0 1 3 h01 h13 h03.symm
  · exact no_tri 1 0 2 3 h02 h23 h03.symm
  · exact no_tri 0 0 2 3 h02 h23 h03.symm
  · exact no_tri 1 0 1 3 h01 h13 h03.symm
  · exact no_tri 1 0 1 2 h01 h12 h02.symm
  · exact no_tri 0 1 2 3 h12 h23 h13.symm

end BrualdiHollingsworthConjecture
