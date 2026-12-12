/-
Copyright 2025 The Formal Conjectures Authors.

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

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
public import Mathlib.Data.Set.Card

@[expose] public section

variable {V α ι : Type*} {G : SimpleGraph V} {n : ℕ}

namespace SimpleGraph

@[inherit_doc] scoped notation "χ(" G ")" => chromaticNumber G

lemma lt_chromaticNumber_iff_not_colorable : n < G.chromaticNumber ↔ ¬ G.Colorable n := by
  rw [← chromaticNumber_le_iff_colorable, not_le]

lemma le_chromaticNumber_iff_not_colorable (hn : n ≠ 0) :
    n ≤ G.chromaticNumber ↔ ¬ G.Colorable (n - 1) := by
  let n + 1 := n; simp [ENat.add_one_le_iff, lt_chromaticNumber_iff_not_colorable]

lemma card_div_indepNum_le_chromaticNumber : ⌈(Nat.card V / α(G) : ℚ≥0)⌉₊ ≤ G.chromaticNumber := by
  cases finite_or_infinite V
  swap; · simp
  cases nonempty_fintype V
  simp only [Nat.card_eq_fintype_card, le_chromaticNumber_iff_coloring, Nat.ceil_le]
  refine fun m c ↦ div_le_of_le_mul₀ (by simp) (by simp) ?_
  norm_cast
  rw [← mul_one (Fintype.card V), ← Fintype.card_fin m]
  refine Finset.card_mul_le_card_mul (c · = ·)
    (by simp [Finset.bipartiteAbove, Finset.filter_nonempty_iff])
    fun b _ ↦ IsIndepSet.card_le_indepNum ?_
  simpa [IsIndepSet, Set.Pairwise, Coloring.colorClass] using
    fun x hx y hy _ ↦ c.not_adj_of_mem_colorClass hx hy

instance (f : ι → V) : Std.Symm fun i j ↦ G.Adj (f i) (f j) where symm _ _ := .symm

variable (G) in
/-- A set of edges is critical if deleting them reduces the chromatic number. -/
def IsCriticalEdges (edges : Set (Sym2 V)) : Prop :=
  (G.deleteEdges edges).chromaticNumber < G.chromaticNumber

variable (G) in
/-- An edge is critical if deleting it reduces the chromatic number. -/
def IsCriticalEdge (e : Sym2 V) : Prop := G.IsCriticalEdges ({e} : Set (Sym2 V))

/--
A set of vertices is critical if deleting them reduces the chromatic number.
-/
def Subgraph.IsCriticalVerts (verts : Set V) (G' : G.Subgraph) : Prop :=
  (G'.deleteVerts verts).coe.chromaticNumber < G'.coe.chromaticNumber

/--
A vertex is critical if deleting it reduces the chromatic number.
-/
def Subgraph.IsCriticalVertex (v : V) (G' : G.Subgraph) : Prop := G'.IsCriticalVerts {v}

variable (G)

/--
A graph `G` is `k`-critical (or vertex-critical) if its chromatic number is `k`,
and deleting any single vertex reduces the chromatic number.
-/
def IsCritical (k : ℕ) : Prop := G.chromaticNumber = k ∧ ∀ v, (⊤ : G.Subgraph).IsCriticalVertex v

theorem not_isCritical_of_fintype_lt [Fintype V] (k : ℕ) (hk : Fintype.card V < k) :
   ¬G.IsCritical k := by
  simp [IsCritical]
  intro h
  have := h ▸ SimpleGraph.chromaticNumber_le_iff_colorable.2 G.colorable_of_fintype
  simp at this
  grind

open SimpleGraph

set_option backward.isDefEq.respectTransparency false in
theorem colorable_iff_induce_eq_bot (G : SimpleGraph V) (n : ℕ) :
    G.Colorable n ↔ ∃ coloring : V → Fin n, ∀ i, G.induce {v | coloring v = i} = ⊥ := by
  refine ⟨fun ⟨a, h⟩ ↦ ⟨a, fun i ↦ ?_⟩, fun ⟨w, h⟩ ↦ ⟨w, @fun a b h_adj ↦ ?_⟩⟩
  · rw [SimpleGraph.eq_bot_iff_forall_not_adj]
    rintro ⟨u, huv⟩ ⟨v, rfl⟩ huv'
    exact (h huv').ne huv
  specialize h (w a)
  contrapose h
  intro hG
  have : ¬ ((SimpleGraph.induce {v | w v = w a} G).Adj ⟨a, by rfl⟩ ⟨b, by simp_all⟩) :=
    hG ▸ fun a ↦ a
  exact this h_adj

/--
`G.Cocolorable n` means that the vertices of `G` can be colored with `n` colors so that each
color class induces either an independent set or a complete graph.
-/
def Cocolorable (G : SimpleGraph V) (n : ℕ) : Prop := ∃ coloring : V → Fin n,
  ∀ i, G.induce {v | coloring v = i} = ⊥ ∨ G.induce {v | coloring v = i} = ⊤

example (G : SimpleGraph V) (n : ℕ) : G.Colorable n → SimpleGraph.Cocolorable G n := by
  simp [colorable_iff_induce_eq_bot, Cocolorable]
  aesop

/--
The cochromatic number of a graph is the minimal number of colors needed to color its vertices
so that each color class induces either an independent set or a complete graph.
This is `⊤` (infinity) iff `G` isn't cocolorable with finitely many colors.

If `G` is cocolorable, then `ENat.toNat G.cochromaticNumber` is the `ℕ`-valued cochromatic number.
-/
noncomputable def cochromaticNumber (G : SimpleGraph V) : ℕ∞ := ⨅ n ∈ Set.ofPred G.Cocolorable, (n : ℕ∞)

/-- The chromatic cardinal is the minimal number of colors need to color it. In contrast to
`chromaticNumber`, which assigns `⊤ : ℕ∞` to all non-finitely colorable graphs, this definition
returns a `Cardinal` and can therefore distinguish between different infinite chromatic numbers. -/
noncomputable def chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

section

open scoped Cardinal

theorem chromaticCardinal_le_of_colorable {V : Type} (G : SimpleGraph V) {n : ℕ}
    (h : G.Colorable n) : G.chromaticCardinal ≤ n := by
  obtain ⟨c⟩ := h
  apply csInf_le (OrderBot.bddBelow _)
  exact ⟨Fin n, by simp, ⟨c⟩⟩

theorem colorable_of_chromaticCardinal_lt {V : Type} (G : SimpleGraph V) {n : ℕ}
    (h : G.chromaticCardinal < (n + 1 : ℕ)) : G.Colorable n := by
  have hne : {κ : Cardinal | ∃ (C : Type) (_ : #C = κ), Nonempty (G.Coloring C)}.Nonempty :=
    ⟨#V, V, rfl, ⟨Coloring.mk id fun h => G.ne_of_adj h⟩⟩
  obtain ⟨α, hα, ⟨c⟩⟩ := csInf_mem hne
  have hlt : #α < (n + 1 : ℕ) := by
    rw [hα]
    exact h
  rw [Nat.cast_succ, ← Cardinal.succ_natCast, Order.lt_succ_iff] at hlt
  have : #α ≤ #(Fin n) := by simpa using hlt
  obtain ⟨e⟩ := this
  exact ⟨(Embedding.completeGraph e).toHom.comp c⟩

theorem chromaticCardinal_eq_natCast {V : Type} (G : SimpleGraph V) (n : ℕ)
    (h₁ : G.Colorable (n + 1)) (h₂ : ¬ G.Colorable n) :
    G.chromaticCardinal = (n + 1 : ℕ) :=
  le_antisymm (chromaticCardinal_le_of_colorable G h₁)
    (not_lt.1 fun h => h₂ (colorable_of_chromaticCardinal_lt G h))

/-- A graph which is not `3`-colourable contains a finite induced subgraph of chromatic
number `4`. -/
theorem exists_isContained_chromaticCardinal_eq_four {V : Type} (G : SimpleGraph V)
    (hG : ¬ G.Colorable 3) :
    ∃ (W : Type) (H : SimpleGraph W), H.chromaticCardinal = 4 ∧ H ⊑ G := by
  -- By compactness, some finite induced subgraph is not `3`-colourable.
  have hex : ∃ n, ∃ S : Set V, S.Finite ∧ S.ncard = n ∧ ¬ (G.induce S).Colorable 3 := by
    by_contra hcon
    push Not at hcon
    apply hG
    obtain ⟨f⟩ := nonempty_hom_of_forall_finite_subgraph_hom
      (F := (⊤ : SimpleGraph (Fin 3))) (G := G) fun G' hG' =>
        (hcon _ G'.verts hG' rfl).some.comp ⟨id, fun h => G'.adj_sub h⟩
    exact ⟨f⟩
  classical
  obtain ⟨S, hSfin, hScard, hSnot⟩ := Nat.find_spec hex
  have hmin : ∀ T : Set V, T.Finite → T.ncard < Nat.find hex → (G.induce T).Colorable 3 :=
    fun T hT hlt => by
      by_contra hc
      exact Nat.find_min hex hlt ⟨T, hT, rfl, hc⟩
  have hSne : S.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    subst he
    exact hSnot ⟨Coloring.mk (fun w => absurd w.2 (Set.notMem_empty _))
      fun {a} _ => absurd a.2 (Set.notMem_empty _)⟩
  obtain ⟨v, hv⟩ := hSne
  obtain ⟨c⟩ := hmin (S \ {v}) hSfin.sdiff (by
    rw [← hScard]
    exact Set.ncard_sdiff_singleton_lt_of_mem hv hSfin)
  have h4 : (G.induce S).Colorable 4 := by
    refine ⟨Coloring.mk
      (fun w => if h : (w : V) = v then 3 else (c ⟨w, w.2, h⟩).castSucc) ?_⟩
    intro a b hab
    by_cases ha : (a : V) = v <;> by_cases hb : (b : V) = v
    · exact absurd (ha.trans hb.symm) (G.ne_of_adj hab)
    · simp only [ha, hb, dite_true, dite_false]
      exact (Fin.castSucc_lt_last _).ne'
    · simp only [ha, hb, dite_true, dite_false]
      exact (Fin.castSucc_lt_last _).ne
    · simp only [ha, hb, dite_false]
      intro heq
      exact c.valid (show (G.induce (S \ {v})).Adj ⟨a, a.2, ha⟩ ⟨b, b.2, hb⟩ from hab)
        (Fin.castSucc_injective _ heq)
  refine ⟨S, G.induce S, ?_, ⟨⟨(Embedding.induce (G := G) S).toHom,
    (Embedding.induce (G := G) S).injective⟩⟩⟩
  rw [chromaticCardinal_eq_natCast (G.induce S) 3 h4 hSnot]
  norm_num

theorem not_colorable_three_of_chromaticCardinal_eq_aleph0 {V : Type} {G : SimpleGraph V}
    (h : G.chromaticCardinal = ℵ₀) : ¬ G.Colorable 3 := fun hc => by
  have := chromaticCardinal_le_of_colorable G hc
  rw [h] at this
  exact absurd this (not_le.2 (Cardinal.natCast_lt_aleph0 (n := 3)))

end

/-- The maximum size of the union of k finite independent sets. -/
noncomputable def indepNumK (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {n | ∃ f : Fin k → Set V, (∀ i, G.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}

/-- A finite graph is CDS-colorable if it has a proper coloring
by natural numbers such that for all `k > 0`, the number of
vertices with color `< k` equals the maximum size of
the union of `k` independent sets. -/
def CDSColorable [Fintype α] (G : SimpleGraph α) : Prop :=
    ∃ (C : G.Coloring Nat), ∀ k : Nat,
   ∑ i < k, (C.colorClass i).ncard = indepNumK G k

/-- A homomorphism `f : H →g G` is rainbow for an edge labeling `c` of `G` if it maps distinct
edges of `H` to edges of `G` with distinct labels. -/
def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop :=
  Function.Injective (c.pullback f)

/--
The anti-Ramsey number $\mathrm{AR}(n, H)$: the maximum number of colors in an edge coloring of
$K_n$ (that is, a labeling of the edges of $K_n$ using every color) that contains no rainbow copy
of $H$, i.e. no injective homomorphism (copy) of $H$ whose edges all receive different colors.
-/
noncomputable def antiRamseyNum {α : Type*} [Fintype α] (H : SimpleGraph α) (n : ℕ) : ℕ :=
  sSup {k | ∃ c : TopEdgeLabeling (Fin n) (Fin k), Function.Surjective c ∧
    ∀ f : H.Copy ⊤, ¬IsRainbow f.toHom c}
