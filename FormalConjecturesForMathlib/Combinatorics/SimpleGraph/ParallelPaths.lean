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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card

/-!
# Minimal vertex cuts of parallel paths

Take paths with a common pair of endpoints and disjoint interiors. Choosing one internal
vertex from every path gives a minimal vertex cut. With at least two nonempty interiors,
the endpoints form an additional minimal cut.

For the case of three internal vertices per path, see Seymour's construction in
[Erdős, p. 81](https://users.renyi.hu/~p_erdos/1988-27.pdf#page=1).
-/

@[expose] public section

namespace SimpleGraph

/-- A vertex set minimal under inclusion among those whose removal disconnects the graph. -/
def IsMinimalVertexCut {V : Type*} (G : SimpleGraph V) (T : Set V) : Prop :=
  ¬ (G.induce Tᶜ).Preconnected ∧ ∀ S ⊂ T, (G.induce Sᶜ).Preconnected

/-- Relabelling the vertices preserves inclusion-minimal vertex cuts. -/
theorem IsMinimalVertexCut.image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {T : Set V} (h : G.IsMinimalVertexCut T) (e : G ≃g H) :
    H.IsMinimalVertexCut (e '' T) := by
  have conn (S : Set W) : (H.induce Sᶜ).Preconnected ↔ (G.induce (e ⁻¹' S)ᶜ).Preconnected :=
    (e.induce (e.bijective.bijOn_preimage (t := Sᶜ))).preconnected_iff.symm
  have pre : e ⁻¹' (e '' T) = T := Set.preimage_image_eq _ e.injective
  constructor
  · intro hc
    apply h.1
    exact (congrArg (fun A : Set V ↦ (G.induce Aᶜ).Preconnected) pre).mp ((conn _).mp hc)
  · intro S hS
    apply (conn S).mpr
    apply h.2
    have strict : StrictMono (Set.preimage e) :=
      Set.monotone_preimage.strictMono_of_injective e.surjective.preimage_injective
    simpa only [pre] using strict hS

/-- An induced graph is preconnected precisely when every predicate invariant along its
edges is constant on the vertex set. -/
theorem preconnected_induce_iff_forall_invariant {V : Type*} (G : SimpleGraph V) (s : Set V) :
    (G.induce s).Preconnected ↔ ∀ P : V → Prop,
      (∀ x ∈ s, ∀ y ∈ s, G.Adj x y → (P x ↔ P y)) →
      ∀ x ∈ s, ∀ y ∈ s, (P x ↔ P y) := by
  constructor
  · intro hc P h x hx y hy
    obtain ⟨w⟩ := hc ⟨x, hx⟩ ⟨y, hy⟩
    have walk {a b : s} (w : (G.induce s).Walk a b) : P a ↔ P b := by
      induction w with
      | nil => rfl
      | @cons a b c hab _ ih => exact (h a a.property b b.property hab).trans ih
    exact walk w
  · intro h x y
    let P (z : V) := ∃ hz : z ∈ s, (G.induce s).Reachable x ⟨z, hz⟩
    have hp (a : V) (ha : a ∈ s) (b : V) (hb : b ∈ s) (hab : G.Adj a b) : P a ↔ P b := by
      have step : (G.induce s).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
        (show (G.induce s).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab).reachable
      exact ⟨fun ⟨_, p⟩ ↦ ⟨hb, p.trans step⟩, fun ⟨_, p⟩ ↦ ⟨ha, p.trans step.symm⟩⟩
    obtain ⟨_, p⟩ := (h P hp x x.property y y.property).mp ⟨x.property, .rfl⟩
    exact p

namespace ParallelPaths

/-- Two terminals and a row of `n` internal vertices on each path indexed by `ι`. -/
abbrev Vertex (ι : Type*) (n : ℕ) := Bool ⊕ (ι × Fin n)

variable {ι : Type*} {n : ℕ}

/-- The vertex at position `k` on path `i`. Positions beyond the last internal vertex
map to the right terminal. -/
def vertex (n : ℕ) (i : ι) : ℕ → Vertex ι n
  | 0 => .inl false
  | k + 1 => if h : k < n then .inr (i, ⟨k, h⟩) else .inl true

@[simp] theorem vertex_zero (i : ι) : vertex n i 0 = .inl false := rfl

@[simp] theorem vertex_internal (i : ι) (k : Fin n) :
    vertex n i (k.val + 1) = .inr (i, k) := by simp [vertex, k.isLt]

@[simp] theorem vertex_last (i : ι) : vertex n i (n + 1) = .inl true := by simp [vertex]

/-- The graph of internally disjoint paths of length `n + 1` with common terminals. -/
def graph (ι : Type*) (n : ℕ) : SimpleGraph (Vertex ι n) :=
  .fromRel fun x y ↦ ∃ i k, k ≤ n ∧ x = vertex n i k ∧ y = vertex n i (k + 1)

/-- A transversal takes one internal vertex on each path. -/
def transversal (f : ι → Fin n) : Set (Vertex ι n) :=
  {v | match v with
       | .inl _ => False
       | .inr (i, j) => j = f i}

@[simp] theorem vertex_mem_transversal (f : ι → Fin n) (i : ι) (k : ℕ) :
    vertex n i k ∈ transversal f ↔ k = (f i).val + 1 := by
  cases k with
  | zero => simp [vertex, transversal]
  | succ k =>
    by_cases h : k < n
    · simp [vertex, h, transversal, Fin.ext_iff]
    · have hne : k ≠ (f i).val := fun he ↦ h (he ▸ (f i).isLt)
      simp [vertex, h, hne, transversal]

private theorem preconnected_iff (S : Set (Vertex ι n)) :
    ((graph ι n).induce Sᶜ).Preconnected ↔ ∀ P : Vertex ι n → Prop,
      (∀ i k, k ≤ n → vertex n i k ∉ S → vertex n i (k + 1) ∉ S →
        (P (vertex n i k) ↔ P (vertex n i (k + 1)))) →
      ∀ x ∉ S, ∀ y ∉ S, (P x ↔ P y) := by
  rw [preconnected_induce_iff_forall_invariant]
  constructor
  · intro hc P step
    apply hc P
    intro x hx y hy h
    rcases h.2 with ⟨i, k, hk, rfl, rfl⟩ | ⟨i, k, hk, rfl, rfl⟩
    · exact step i k hk hx hy
    · exact (step i k hk hy hx).symm
  · intro hc P edges
    apply hc P
    intro i k hk hx hy
    by_cases h : vertex n i k = vertex n i (k + 1)
    · rw [h]
    · exact edges _ hx _ hy ⟨h, Or.inl ⟨i, k, hk, rfl, rfl⟩⟩

private theorem invariant_on_interval {S : Set (Vertex ι n)} {P : Vertex ι n → Prop}
    (step : ∀ i k, k ≤ n → vertex n i k ∉ S → vertex n i (k + 1) ∉ S →
      (P (vertex n i k) ↔ P (vertex n i (k + 1))))
    (i : ι) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n + 1)
    (safe : ∀ k, a ≤ k → k ≤ b → vertex n i k ∉ S) :
    P (vertex n i a) ↔ P (vertex n i b) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    exact (ih (by omega) (fun k hk hkb ↦ safe k hk (by omega))).trans
      (step i b (by omega) (safe b hab (by omega)) (safe _ (by omega) le_rfl))

private def beforeCut (f : ι → Fin n) : Vertex ι n → Prop
  | .inl b => b = false
  | .inr (i, k) => k < f i

private theorem before_vertex (f : ι → Fin n) (i : ι) (k : ℕ) :
    beforeCut f (vertex n i k) ↔ k < (f i).val + 1 := by
  cases k with
  | zero => simp [vertex, beforeCut]
  | succ k =>
    by_cases h : k < n
    · simp [vertex, h, beforeCut, Fin.lt_def]
    · have hf := (f i).isLt
      simp [vertex, h, beforeCut, show ¬k < (f i).val by omega]

/-- Removing one internal vertex from each path separates the terminals. Restoring any
selected vertex leaves an intact path and reconnects the graph. -/
theorem isMinimalVertexCut_transversal (f : ι → Fin n) :
    (graph ι n).IsMinimalVertexCut (transversal f) := by
  constructor
  · intro hc
    have sep := (preconnected_iff _).mp hc (beforeCut f) (by
      intro i k _ ha hb
      rw [before_vertex, before_vertex]
      simp only [vertex_mem_transversal] at ha hb
      omega)
    exact Bool.noConfusion ((sep (.inl false) (by simp [transversal])
      (.inl true) (by simp [transversal])).mp rfl)
  · intro S hS
    obtain ⟨x, hx, hxS⟩ := Set.exists_of_ssubset hS
    obtain ⟨j, rfl⟩ : ∃ j, x = Sum.inr (j, f j) := by
      rcases x with b | ⟨i, k⟩
      · exact False.elim hx
      · exact ⟨i, by rw [show k = f i from hx]⟩
    have only {i : ι} {k : ℕ} (h : vertex n i k ∈ S) : k = (f i).val + 1 :=
      (vertex_mem_transversal f i k).mp (hS.le h)
    apply (preconnected_iff _).mpr
    intro P step
    have lr : P (.inl false) ↔ P (.inl true) := by
      simpa only [vertex_zero, vertex_last] using
        invariant_on_interval step j 0 (n + 1) (by omega) le_rfl
          (fun k _ _ hk ↦ hxS (by simpa only [only hk, vertex_internal] using hk))
    have root (x : Vertex ι n) (hx : x ∉ S) : P (.inl false) ↔ P x := by
      rcases x with (_ | _) | ⟨i, k⟩
      · rfl
      · exact lr
      · by_cases h : k ≤ f i
        · simpa only [vertex_zero, vertex_internal] using
            invariant_on_interval step i 0 (k.val + 1) (by omega) (by omega) (by
              intro l _ hl hbad
              have hlf := only hbad
              have hlk : l = k.val + 1 := by
                change k.val ≤ (f i).val at h
                omega
              exact hx (by simpa only [hlk, vertex_internal] using hbad))
        · apply lr.trans
          symm
          simpa only [vertex_internal, vertex_last] using
            invariant_on_interval step i (k.val + 1) (n + 1) (by omega) le_rfl (by
              intro l hl _ hbad
              have hlf := only hbad
              change ¬ k.val ≤ (f i).val at h
              omega)
    exact fun x hx y hy ↦ (root x hx).symm.trans (root y hy)

/-- The two common endpoints of the paths. -/
def terminals (ι : Type*) (n : ℕ) : Set (Vertex ι n) := {v | v.isLeft}

private theorem vertex_mem_terminals (i : ι) (k : ℕ) (hk : k ≤ n + 1) :
    vertex n i k ∈ terminals ι n ↔ k = 0 ∨ k = n + 1 := by
  cases k with
  | zero => simp [vertex, terminals]
  | succ k =>
    by_cases h : k < n
    · simp [vertex, h, terminals, Nat.ne_of_lt h]
    · have : k = n := by omega
      simp [this, vertex, terminals]

private def inBranch (j : ι) : Vertex ι n → Prop
  | .inl _ => False
  | .inr (i, _) => i = j

private theorem inBranch_vertex {i j : ι} {k : ℕ} (h : vertex n i k ∉ terminals ι n) :
    inBranch j (vertex n i k) ↔ i = j := by
  cases k with
  | zero => exact False.elim (h (by simp [terminals]))
  | succ k =>
    by_cases hk : k < n
    · simp [vertex, hk, inBranch]
    · exact False.elim (h (by simp [vertex, hk, terminals]))

/-- Removing both terminals separates the interiors of distinct paths. Either terminal alone
connects all surviving interiors. -/
theorem isMinimalVertexCut_terminals [Nontrivial ι] (hn : 0 < n) :
    (graph ι n).IsMinimalVertexCut (terminals ι n) := by
  constructor
  · obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    intro hc
    have sep := (preconnected_iff _).mp hc (inBranch i) (by
      intro t k _ hk hl
      rw [inBranch_vertex hk, inBranch_vertex hl])
    exact hij ((sep (.inr (i, ⟨0, hn⟩)) (by simp [terminals])
      (.inr (j, ⟨0, hn⟩)) (by simp [terminals])).mp rfl).symm
  · intro S hS
    obtain ⟨x, hTerminal, hfree⟩ := Set.exists_of_ssubset hS
    obtain ⟨b, rfl⟩ : ∃ b, x = Sum.inl b := by
      rcases x with b | v
      · exact ⟨b, rfl⟩
      · simp [terminals] at hTerminal
    apply (preconnected_iff _).mpr
    intro P step
    have same (i : ι) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n + 1)
        (haS : vertex n i a ∉ S) (hbS : vertex n i b ∉ S) :
        P (vertex n i a) ↔ P (vertex n i b) := by
      apply invariant_on_interval step i a b hab hb
      intro k hak hkb hk
      rcases (vertex_mem_terminals i k (by omega)).mp (hS.le hk) with h | h
      · exact haS (by simpa only [show k = a by omega] using hk)
      · exact hbS (by simpa only [show k = b by omega] using hk)
    have root (x : Vertex ι n) (hx : x ∉ S) : P (.inl b) ↔ P x := by
      obtain ⟨i, k, hk, rfl⟩ : ∃ (i : ι) (k : ℕ), k ≤ n + 1 ∧ x = vertex n i k := by
        rcases x with (_ | _) | ⟨i, k⟩
        · exact ⟨Classical.arbitrary ι, 0, by omega, rfl⟩
        · exact ⟨Classical.arbitrary ι, n + 1, le_rfl, (vertex_last _).symm⟩
        · exact ⟨i, k.val + 1, by omega, (vertex_internal i k).symm⟩
      cases b with
      | false => exact same i 0 k (by omega) hk hfree hx
      | true => simpa only [vertex_last] using
          (same i k (n + 1) hk le_rfl hx (by simpa only [vertex_last] using hfree)).symm
    exact fun x hx y hy ↦ (root x hx).symm.trans (root y hy)

/-- A graph of parallel paths with at least two paths and at least one internal vertex per
path has more than `n ^ Fintype.card ι` inclusion-minimal vertex cuts. -/
theorem pow_lt_ncard_minimalVertexCuts (ι : Type*) [Fintype ι] [Nontrivial ι] {n : ℕ}
    (hn : 0 < n) : n ^ Fintype.card ι < {T | (graph ι n).IsMinimalVertexCut T}.ncard := by
  classical
  let family := Set.range (transversal : (ι → Fin n) → Set (Vertex ι n))
  have hinj : Function.Injective (transversal : (ι → Fin n) → Set (Vertex ι n)) := by
    intro f g h
    funext i
    have hmem : Sum.inr (i, f i) ∈ transversal f := rfl
    rw [h] at hmem
    exact hmem
  have hnew : terminals ι n ∉ family := by
    rintro ⟨f, hf⟩
    have hmem : Sum.inl false ∈ terminals ι n := by simp [terminals]
    rw [← hf] at hmem
    exact hmem
  have hsub : insert (terminals ι n) family ⊆ {T | (graph ι n).IsMinimalVertexCut T} := by
    rintro _ (rfl | ⟨f, rfl⟩)
    · exact isMinimalVertexCut_terminals hn
    · exact isMinimalVertexCut_transversal f
  have hcard := Set.ncard_le_ncard hsub
  rw [Set.ncard_insert_of_notMem hnew, Set.ncard_range_of_injective hinj,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at hcard
  exact hcard

end ParallelPaths
end SimpleGraph
