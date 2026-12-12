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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# List colourings

`IsKChoosable G k` says that `G` is $k$-choosable, and `listChromaticNumber G` is the list
chromatic number (choice number) $\chi_L(G)$ of Erdős, Rubin and Taylor.

## References

* P. Erdős, A. L. Rubin and H. Taylor, *Choosability in graphs*. Proceedings of the West Coast
  Conference on Combinatorics, Graph Theory and Computing (1979), Congress. Numer. XXVI (1980),
  125-157.
-/

namespace SimpleGraph

/--
A graph $G$ is $k$-choosable if for any assignment of a list of $k$ colours to each vertex of $G$
(perhaps different lists for different vertices) a colouring of each vertex by a colour on its list
can be chosen such that adjacent vertices receive distinct colours.
-/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

/--
The list chromatic number $\chi_L(G)$, defined to be the minimal $k$ such that $G$ is
$k$-choosable. It is `0` if $G$ is not $k$-choosable for any $k$, which can only happen for an
infinite graph.
-/
noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

/-- A $k$-choosable graph is $k$-colourable: give every vertex the list $\{0, \ldots, k-1\}$. -/
theorem IsKChoosable.colorable {V : Type*} {G : SimpleGraph V} {k : ℕ} (h : G.IsKChoosable k) :
    G.Colorable k := by
  obtain ⟨C, hC⟩ := h (fun _ => Finset.range k) (fun _ => Finset.card_range k)
  exact ⟨Coloring.mk (fun v => ⟨C v, Finset.mem_range.1 (hC v)⟩)
    fun hab heq => C.valid hab (congrArg Fin.val heq)⟩

/-- Choosability is monotone in the list size: every $m$-choosable graph is $k$-choosable for
`m ≤ k`. -/
theorem IsKChoosable.mono {V : Type*} {G : SimpleGraph V} {m k : ℕ}
    (h : G.IsKChoosable m) (hmk : m ≤ k) : G.IsKChoosable k := by
  intro L hL
  have hsub : ∀ v, ∃ s ⊆ L v, s.card = m :=
    fun v => Finset.exists_subset_card_eq (hmk.trans_eq (hL v).symm)
  choose L' hL'sub hL'card using hsub
  obtain ⟨C, hC⟩ := h L' hL'card
  exact ⟨C, fun v => hL'sub v (hC v)⟩

/-- Graph isomorphisms preserve $k$-choosability. -/
theorem IsKChoosable.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : G ≃g H) (h : G.IsKChoosable k) : H.IsKChoosable k := by
  intro L hL
  obtain ⟨C, hC⟩ := h (L ∘ e) (fun v => hL (e v))
  refine ⟨C.comp e.symm.toHom, fun w => ?_⟩
  simpa using hC (e.symm w)

/-- Isomorphic graphs have the same list chromatic number. -/
theorem listChromaticNumber_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.listChromaticNumber = H.listChromaticNumber := by
  unfold listChromaticNumber
  congr 1
  ext k
  exact ⟨IsKChoosable.of_iso e, IsKChoosable.of_iso e.symm⟩

/-- An empty graph is $0$-choosable. -/
theorem isKChoosable_zero_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.IsKChoosable 0 :=
  fun _ _ => ⟨Coloring.mk isEmptyElim fun {v} => isEmptyElim v, isEmptyElim⟩

/-- An empty graph has list chromatic number `0`. -/
theorem listChromaticNumber_eq_zero_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.listChromaticNumber = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le G.isKChoosable_zero_of_isEmpty)

private theorem exists_injective_mem_of_card_eq :
    ∀ {n : ℕ} (L : Fin n → Finset ℕ), (∀ i, (L i).card = n) →
      ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ i, f i ∈ L i
  | 0, _, _ => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1, L, hL => by
    have hsub : ∀ i : Fin n, ∃ s ⊆ L i.castSucc, s.card = n :=
      fun i => Finset.exists_subset_card_eq (by rw [hL]; exact Nat.le_succ n)
    choose L' hL'sub hL'card using hsub
    obtain ⟨f', hf'inj, hf'mem⟩ := exists_injective_mem_of_card_eq L' hL'card
    have hcard : (Finset.univ.image f').card < (L (Fin.last n)).card := by
      calc (Finset.univ.image f').card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := by simp
        _ < n + 1 := Nat.lt_succ_self n
        _ = (L (Fin.last n)).card := (hL (Fin.last n)).symm
    obtain ⟨c, hcL, hcnmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨Fin.lastCases c f', ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
        intro hij
      · rfl
      · exfalso
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
        exact hcnmem (hij ▸ Finset.mem_image_of_mem f' (Finset.mem_univ j'))
      · exfalso
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
        exact hcnmem (hij.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ i'))
      · simp only [Fin.lastCases_castSucc] at hij
        exact congrArg Fin.castSucc (hf'inj hij)
    · refine Fin.lastCases ?_ (fun i' => ?_)
      · simpa using hcL
      · simpa using hL'sub i' (hf'mem i')

/-- Every finite graph is `|V|`-choosable: assign distinct colours greedily from lists of size
`|V|`. -/
theorem isKChoosable_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsKChoosable (Fintype.card V) := by
  intro L hL
  let e := (Fintype.equivFin V).symm
  obtain ⟨f, hfinj, hfmem⟩ := exists_injective_mem_of_card_eq (L ∘ e) (fun i => hL (e i))
  refine ⟨Coloring.mk (fun v => f (e.symm v)) fun hab heq =>
    G.ne_of_adj hab (e.symm.injective (hfinj heq)), fun v => ?_⟩
  change f (e.symm v) ∈ L v
  simpa [e] using hfmem (e.symm v)

/-- Every finite graph is $k$-choosable for some $k$. -/
theorem exists_isKChoosable {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ k, G.IsKChoosable k := by
  have := Fintype.ofFinite V
  exact ⟨Fintype.card V, G.isKChoosable_card⟩

/-- A finite graph is choosable with list size equal to its list chromatic number. -/
theorem isKChoosable_listChromaticNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsKChoosable G.listChromaticNumber :=
  Nat.sInf_mem G.exists_isKChoosable

/-- The chromatic number of a finite graph never exceeds its list chromatic number. -/
theorem chromaticNumber_le_listChromaticNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ G.listChromaticNumber :=
  G.isKChoosable_listChromaticNumber.colorable.chromaticNumber_le

/-- The list chromatic number of a finite graph is at most the number of vertices. -/
theorem listChromaticNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.listChromaticNumber ≤ Fintype.card V :=
  Nat.sInf_le G.isKChoosable_card

/-- The complete graph on `V` has list chromatic number `|V|`. -/
theorem listChromaticNumber_top {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).listChromaticNumber = Fintype.card V := by
  refine le_antisymm (listChromaticNumber_le_card _) ?_
  exact_mod_cast (chromaticNumber_top (V := V)).symm.trans_le
    (chromaticNumber_le_listChromaticNumber (⊤ : SimpleGraph V))

end SimpleGraph
