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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Finset.Max

/-!
# Rooted phylogenetic trees

A rooted phylogenetic tree is represented by its hierarchy of clusters. Each cluster consists
of the leaf labels descending from one vertex. The tree can be recovered by ordering its
clusters by inclusion, with the full leaf set at the root.

* [Semple and Steel, *Phylogenetics*, §3.5](https://doi.org/10.1093/oso/9780198509424.001.0001)
* [Schaller, Hellmuth and Stadler, *A simpler linear-time algorithm for the common refinement
  of rooted phylogenetic trees on a common leaf set*](https://pmc.ncbi.nlm.nih.gov/articles/PMC8647445/)
-/

@[expose] public section

/-- A hierarchy of nonempty clusters on `leaves`, representing a rooted phylogenetic tree.
Two clusters must be nested or disjoint, and every leaf has its singleton cluster. -/
structure RootedPhylogeneticTree {α : Type*} [DecidableEq α] (leaves : Finset α) where
  clusters : Finset (Finset α)
  root_mem : leaves ∈ clusters
  empty_notMem : ∅ ∉ clusters
  cluster_subset : ∀ C ∈ clusters, C ⊆ leaves
  singleton_mem : ∀ a ∈ leaves, {a} ∈ clusters
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

namespace RootedPhylogeneticTree

variable {α β : Type*}

/-- Relabel a family of clusters by an embedding of leaf labels. -/
def mapClusters (e : α ↪ β) (clusters : Finset (Finset α)) : Finset (Finset β) :=
  clusters.map (Finset.mapEmbedding e).toEmbedding

@[simp] theorem mapClusters_refl (clusters : Finset (Finset α)) :
    mapClusters (Function.Embedding.refl α) clusters = clusters := by
  ext C
  simp [mapClusters]

theorem mapClusters_trans {γ : Type*} (e : α ↪ β) (f : β ↪ γ) (clusters : Finset (Finset α)) :
    mapClusters f (mapClusters e clusters) = mapClusters (e.trans f) clusters := by
  simp only [mapClusters, Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro C
  exact Finset.map_map e f C

theorem mapClusters_equiv_trans {γ : Type*} (e : α ≃ β) (f : β ≃ γ)
    (clusters : Finset (Finset α)) :
    mapClusters (e.trans f).toEmbedding clusters =
      mapClusters f.toEmbedding (mapClusters e.toEmbedding clusters) :=
  (mapClusters_trans e.toEmbedding f.toEmbedding clusters).symm

@[simp] theorem mapClusters_symm (e : α ≃ β) (clusters : Finset (Finset α)) :
    mapClusters e.symm.toEmbedding (mapClusters e.toEmbedding clusters) = clusters := by
  rw [mapClusters_trans]
  have h : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl α := by
    ext a
    exact e.symm_apply_apply a
  rw [h, mapClusters_refl]

variable [DecidableEq α] {leaves : Finset α}

/-- A tree is binary if each nonsingleton cluster has two disjoint children covering it.
Every proper subcluster of that cluster is contained in one of the two children. -/
def IsBinary (T : RootedPhylogeneticTree leaves) : Prop :=
  ∀ A ∈ T.clusters, 1 < A.card →
    ∃ B ∈ T.clusters, ∃ C ∈ T.clusters, Disjoint B C ∧ B ∪ C = A ∧
      ∀ D ∈ T.clusters, D ⊂ A → D ⊆ B ∨ D ⊆ C

/-- The clusters of the subtree induced by the surviving leaves `S`. Empty intersections are
removed, and equal intersections are identified, which suppresses vertices with one child. -/
def restrictClusters (T : RootedPhylogeneticTree leaves) (S : Finset α) : Finset (Finset α) :=
  (T.clusters.image fun C ↦ C ∩ S).erase ∅

theorem mem_restrictClusters {T : RootedPhylogeneticTree leaves} {S C : Finset α} :
    C ∈ T.restrictClusters S ↔ C.Nonempty ∧ ∃ A ∈ T.clusters, A ∩ S = C := by
  simp [restrictClusters, Finset.nonempty_iff_ne_empty]

/-- The rooted phylogenetic tree induced on a nonempty subset of the leaf labels. -/
def restrict (T : RootedPhylogeneticTree leaves) (S : Finset α) (hS : S ⊆ leaves)
    (hne : S.Nonempty) : RootedPhylogeneticTree S where
  clusters := T.restrictClusters S
  root_mem := mem_restrictClusters.mpr ⟨hne, leaves, T.root_mem, Finset.inter_eq_right.mpr hS⟩
  empty_notMem := by simp [restrictClusters]
  cluster_subset C hC := by
    obtain ⟨_, A, _, rfl⟩ := mem_restrictClusters.mp hC
    exact Finset.inter_subset_right
  singleton_mem a ha := mem_restrictClusters.mpr
    ⟨Finset.singleton_nonempty _, {a}, T.singleton_mem a (hS ha), Finset.singleton_inter_of_mem ha⟩
  laminar A hA B hB := by
    obtain ⟨_, C, hC, rfl⟩ := mem_restrictClusters.mp hA
    obtain ⟨_, D, hD, rfl⟩ := mem_restrictClusters.mp hB
    rcases T.laminar C hC D hD with h | h | h
    · exact Or.inl (Finset.inter_subset_inter_right h)
    · exact Or.inr (Or.inl (Finset.inter_subset_inter_right h))
    · exact Or.inr (Or.inr (h.mono Finset.inter_subset_left Finset.inter_subset_left))

@[simp] theorem restrictClusters_self (T : RootedPhylogeneticTree leaves) :
    T.restrictClusters leaves = T.clusters := by
  ext C
  constructor
  · intro hC
    obtain ⟨_, A, hA, rfl⟩ := mem_restrictClusters.mp hC
    rwa [Finset.inter_eq_left.mpr (T.cluster_subset A hA)]
  · intro hC
    refine mem_restrictClusters.mpr ⟨?_, C, hC, Finset.inter_eq_left.mpr (T.cluster_subset C hC)⟩
    exact Finset.nonempty_iff_ne_empty.mpr fun h ↦ T.empty_notMem (h ▸ hC)

@[simp] theorem restrictClusters_singleton (T : RootedPhylogeneticTree leaves) {a : α}
    (ha : a ∈ leaves) : T.restrictClusters {a} = {{a}} := by
  ext C
  constructor
  · intro hC
    obtain ⟨hne, A, _, rfl⟩ := mem_restrictClusters.mp hC
    obtain ⟨b, hb⟩ := hne
    have hba : b = a := Finset.mem_singleton.mp (Finset.mem_inter.mp hb).2
    simp [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr (hba ▸ (Finset.mem_inter.mp hb).1))]
  · intro hC
    obtain rfl := Finset.mem_singleton.mp hC
    exact mem_restrictClusters.mpr
      ⟨Finset.singleton_nonempty _, {a}, T.singleton_mem a ha, Finset.inter_self _⟩

/-- Restricting a binary tree to a nonempty subset of its leaves preserves binarity. -/
theorem IsBinary.restrict {T : RootedPhylogeneticTree leaves} (hT : T.IsBinary)
    (S : Finset α) (hS : S ⊆ leaves) (hne : S.Nonempty) :
    (T.restrict S hS hne).IsBinary := by
  intro C hC hCcard
  obtain ⟨_, A, hA, hAC⟩ := mem_restrictClusters.mp hC
  let candidates := T.clusters.filter fun D ↦ D ∩ S = C
  have hcandidates : candidates.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hA, hAC⟩⟩
  -- Choose the smallest original cluster inducing C. Both of its children must meet S.
  obtain ⟨M, hM, hmin⟩ := candidates.exists_min_image Finset.card hcandidates
  obtain ⟨hMmem, hMC⟩ := Finset.mem_filter.mp hM
  have hMcard : 1 < M.card := hCcard.trans_le (by
    rw [← hMC]
    exact Finset.card_le_card Finset.inter_subset_left)
  obtain ⟨L, hL, R, hR, hdisj, hunion, hsplit⟩ := hT M hMmem hMcard
  have hcover : (L ∩ S) ∪ (R ∩ S) = C := by
    rw [← Finset.union_inter_distrib_right, hunion, hMC]
  have hcard : L.card + R.card = M.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hLpos : 0 < L.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr fun h ↦ T.empty_notMem (h ▸ hL))
  have hRpos : 0 < R.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr fun h ↦ T.empty_notMem (h ▸ hR))
  have hleft : (L ∩ S).Nonempty := by
    by_contra h
    have hRC : R ∩ S = C := by simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hcover
    have := hmin R (Finset.mem_filter.mpr ⟨hR, hRC⟩)
    omega
  have hright : (R ∩ S).Nonempty := by
    by_contra h
    have hLC : L ∩ S = C := by simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hcover
    have := hmin L (Finset.mem_filter.mpr ⟨hL, hLC⟩)
    omega
  refine ⟨L ∩ S, mem_restrictClusters.mpr ⟨hleft, L, hL, rfl⟩,
    R ∩ S, mem_restrictClusters.mpr ⟨hright, R, hR, rfl⟩,
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left, hcover, ?_⟩
  intro D hD hDC
  obtain ⟨hneD, E, hE, hED⟩ := mem_restrictClusters.mp hD
  have hDneC := (Finset.ssubset_iff_subset_ne.mp hDC).2
  have hEM : E ⊂ M := by
    rcases T.laminar E hE M hMmem with h | h | h
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨h, fun he ↦ hDneC (by rw [← hED, ← hMC, he])⟩
    · have hCD : C ⊆ D := by
        rw [← hMC, ← hED]
        exact Finset.inter_subset_inter_right h
      exact (hDneC (Finset.Subset.antisymm hDC.subset hCD)).elim
    · have hd : Disjoint D C := by
        rw [← hED, ← hMC]
        exact h.mono Finset.inter_subset_left Finset.inter_subset_left
      obtain ⟨x, hx⟩ := hneD
      exact (Finset.disjoint_left.mp hd hx (hDC.subset hx)).elim
  rcases hsplit E hE hEM with h | h
  · left
    rw [← hED]
    exact Finset.inter_subset_inter_right h
  · right
    rw [← hED]
    exact Finset.inter_subset_inter_right h

end RootedPhylogeneticTree
