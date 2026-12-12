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
# Conjectures about Weakly First Countable spaces

This file formalizes the notion of a weakly first countable topological space and some conjectures
around those.

*References:*
* [Ar2013] Arhangeliski, Alexandr. "Selected old open problems in general topology."
  Buletinul Academiei de Ştiinţe a Republicii Moldova. Matematica 73.2-3 (2013): 37-46.
  https://www.math.md/files/basm/y2013-n2-3/y2013-n2-3-(pp37-46).pdf.pdf
* [Ya1976] Yakovlev, N. N. "On the theory of o-metrizable spaces."
  Doklady Akademii Nauk. Vol. 229. No. 6. Russian Academy of Sciences, 1976.
  https://www.mathnet.ru/links/016f74007f9f96fa3aadae05cbd98457/dan40570.pdf (in Russian)
-/

@[expose] public section

open TopologicalSpace Topology Filter
open scoped Cardinal

namespace WeaklyFirstCountable

universe u

/-- A topological space $X$ is called *weakly first countable* if there exists a function
$N : X → ℕ → Set X$, such that:

* For all $x : X, n : ℕ$ we have $x ∈ V x n$
* For all $x : X, n : ℕ$: $V x (n + 1) ⊆ V x n$
* $O ⊆ X$ is open iff $∀ x ∈ O, ∃ n : ℕ, V x n ⊆ O$
-/
class WeaklyFirstCountableTopology (X : Type*) [TopologicalSpace X] : Prop where
  nhds_countable_weak_basis :
    ∃ V : X → ℕ → Set X,
      (∀ (x : X), Antitone (V x) ∧ ∀ (n : ℕ), x ∈ V x n) ∧
        ∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ k : ℕ, V x k ⊆ O

/-- A cellular family is a pairwise-disjoint collection of nonempty open sets. -/
def IsCellularFamily (X : Type u) [TopologicalSpace X] (F : Set (Set X)) : Prop :=
  F.PairwiseDisjoint id ∧ ∀ U ∈ F, IsOpen U ∧ U.Nonempty

/-- The Souslin number of a topological space is the supremum of the cardinalities of its
cellular families. -/
noncomputable def souslinNumber (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ F : {F : Set (Set X) // IsCellularFamily X F}, #(F : Set (Set X))

/-- A space has countable Souslin number when its Souslin number is at most `ℵ₀`. -/
class HasCountableSouslinNumber (X : Type u) [TopologicalSpace X] : Prop where
  souslinNumber_le : souslinNumber X ≤ ℵ₀

/-- There are weakly first countable spaces which are not first countable,
for example the [Arens Space](https://topology.pi-base.org/spaces/S000156). -/
@[category textbook, AMS 54]
theorem exists_weakly_first_countable_not_first_countable : ∃ (X : Type) (_ : TopologicalSpace X),
      WeaklyFirstCountableTopology X ∧ ¬ FirstCountableTopology X := by
  let ArensPt : Type := Option (ℕ ⊕ (ℕ × ℕ))
  let arensV : ArensPt → ℕ → Set ArensPt := fun x n =>
    match x with
    | none => {p | p = none ∨ ∃ m, n ≤ m ∧ p = some (Sum.inl m)}
    | some (Sum.inl m) => {p | p = some (Sum.inl m) ∨ ∃ k, n ≤ k ∧ p = some (Sum.inr (m, k))}
    | some (Sum.inr (m, k)) => {some (Sum.inr (m, k))}
  have arensV_mem : ∀ (x : ArensPt) (n : ℕ), x ∈ arensV x n := by
    rintro (_ | (_ | ⟨m, k⟩)) n <;> simp [arensV]
  have arensV_antitone : ∀ (x : ArensPt), Antitone (arensV x) := by
    rintro (_ | (m | ⟨m, k⟩)) a b hab y hy
    · rcases hy with rfl | ⟨m, hm, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m, hab.trans hm, rfl⟩
    · rcases hy with rfl | ⟨k, hk, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hab.trans hk, rfl⟩
    · exact hy
  let τ : TopologicalSpace ArensPt :=
    { IsOpen := fun O => ∀ x ∈ O, ∃ n : ℕ, arensV x n ⊆ O
      isOpen_univ := fun _ _ => ⟨0, Set.subset_univ _⟩
      isOpen_inter := fun s t hs ht x hx => by
        obtain ⟨ns, hns⟩ := hs x hx.1
        obtain ⟨nt, hnt⟩ := ht x hx.2
        exact ⟨max ns nt, fun y hy =>
          ⟨hns (arensV_antitone x (le_max_left ns nt) hy),
           hnt (arensV_antitone x (le_max_right ns nt) hy)⟩⟩
      isOpen_sUnion := fun S hS x ⟨t, htS, hxt⟩ => by
        obtain ⟨n, hn⟩ := hS t htS x hxt
        exact ⟨n, fun y hy => ⟨t, htS, hn hy⟩⟩ }
  refine ⟨ArensPt, τ, ⟨⟨arensV, fun x => ⟨arensV_antitone x, arensV_mem x⟩, fun _ => Iff.rfl⟩⟩, ?_⟩
  intro hfc
  have hcg : (@nhds ArensPt τ none).IsCountablyGenerated :=
    @FirstCountableTopology.nhds_generated_countable ArensPt τ hfc none
  obtain ⟨B, hB⟩ := Filter.isCountablyGenerated_iff_exists_antitone_basis.mp hcg
  have hexM : ∀ n : ℕ, ∃ M : ℕ, ∀ m, M ≤ m → ∃ K : ℕ, some (Sum.inr (m, K)) ∈ B n := by
    intro n
    obtain ⟨O, hOB, hOopen, htopO⟩ := @mem_nhds_iff ArensPt τ none (B n) |>.mp (hB.mem n)
    obtain ⟨M, hM⟩ := hOopen none htopO
    refine ⟨M, fun m hm => ?_⟩
    have hmidO : some (Sum.inl m) ∈ O := hM (Or.inr ⟨m, hm, rfl⟩)
    obtain ⟨K, hK⟩ := hOopen (some (Sum.inl m)) hmidO
    exact ⟨K, hOB (hK (Or.inr ⟨K, le_rfl, rfl⟩))⟩
  choose Mfn hexK using hexM
  let j : ℕ → ℕ := Nat.rec (Mfn 0) (fun n prev => max (prev + 1) (Mfn (n + 1)))
  have hj_ge : ∀ n, Mfn n ≤ j n := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hj_strict : StrictMono j := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    exact Nat.lt_of_succ_le (le_max_left (j n + 1) (Mfn (n + 1)))
  have hexKn : ∀ n, ∃ K : ℕ, some (Sum.inr (j n, K)) ∈ B n := fun n => hexK n (j n) (hj_ge n)
  choose Kfn hKfn using hexKn
  let W : Set ArensPt := {p | ∀ n : ℕ, p ≠ some (Sum.inr (j n, Kfn n))}
  have hWopen : @IsOpen ArensPt τ W := by
    intro x hx
    rcases x with _ | (m | ⟨m, k⟩)
    · refine ⟨0, fun y hy n hyeq => ?_⟩
      rcases hy with rfl | ⟨m, _, rfl⟩ <;> cases hyeq
    · rcases Classical.em (∃ n, j n = m) with ⟨n0, hn0⟩ | hexj
      · refine ⟨Kfn n0 + 1, fun y hy n hyeq => ?_⟩
        rcases hy with rfl | ⟨k, hk, rfl⟩
        · cases hyeq
        · cases hyeq
          have hneq : n0 = n := hj_strict.injective hn0
          subst hneq; omega
      · refine ⟨0, fun y hy n hyeq => ?_⟩
        rcases hy with rfl | ⟨k, _, rfl⟩
        · cases hyeq
        · cases hyeq; exact hexj ⟨n, rfl⟩
    · refine ⟨0, fun y hy => ?_⟩
      have hyx : y = some (Sum.inr (m, k)) := hy
      rw [hyx]; exact hx
  have htopW : none ∈ W := by intro n h; cases h
  have hWnhds : W ∈ @nhds ArensPt τ none := IsOpen.mem_nhds hWopen htopW
  obtain ⟨n, hnW⟩ := hB.mem_iff.mp hWnhds
  exact hnW (hKfn n) n rfl

/-- Every first countable space is weakly first countable,
simply take $N x$ as a countable neighborhood basis of $x$. -/
@[category test, AMS 54]
instance FirstCountableTopology.weaklyFirstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] : WeaklyFirstCountableTopology X := by
  have has_basis: ∀ a : X, ∃ x : ℕ → Set X, (𝓝 a).HasAntitoneBasis x := by
    intro a
    rw [← Filter.isCountablyGenerated_iff_exists_antitone_basis]
    exact FirstCountableTopology.nhds_generated_countable a
  let U : X → ℕ → Set X := fun x ↦ (has_basis x).choose
  have hU : ∀ x, (𝓝 x).HasAntitoneBasis (U x) :=
    fun x ↦ Exists.choose_spec (has_basis x)
  use U
  constructor
  · exact fun x ↦ ⟨(hU x).antitone, fun n ↦ mem_of_mem_nhds (HasAntitoneBasis.mem (hU x) n)⟩
  intro O
  rw [isOpen_iff_mem_nhds]
  constructor <;> intro h x hx
  · exact (HasAntitoneBasis.mem_iff (hU x)).mp (h x hx)
  · obtain ⟨n, hn⟩ := h x hx
    exact mem_of_superset (HasAntitoneBasis.mem (hU x) n) hn

/-- Every separable space has countable Souslin number. -/
@[category test, AMS 54]
instance hasCountableSouslinNumber_of_separable (X : Type u) [TopologicalSpace X]
    [SeparableSpace X] : HasCountableSouslinNumber X where
  souslinNumber_le := by
    refine ciSup_le' fun F ↦ ?_
    exact (F.property.1.countable_of_isOpen
      (fun U hU ↦ (F.property.2 U hU).1)
      (fun U hU ↦ (F.property.2 U hU).2)).le_aleph0

/-- Problem 2 in [Ar2013]: Give an example in ZFC of a weakly first-
countable compact Hausdorff space X such that $𝔠 < |X|$.

Note: [Ar2013] uses a blanket convention that all spaces are
Tychonoff and "compact" means compact Hausdorff. -/
@[category research open, question, AMS 54]
theorem existsWeaklyFirstCountableCompactBig :
    ∃ (X : Type) (_ : TopologicalSpace X),
      WeaklyFirstCountableTopology X ∧ CompactSpace X ∧ T2Space X ∧
        𝔠 < #X := by
  sorry

/-- Problem 3 in [Ar2013]: Give an example in ZFC of a weakly first-
countable compact Hausdorff space which is not first countable.

Note: [Ar2013] uses a blanket convention that all spaces are
Tychonoff and "compact" means compact Hausdorff. -/
@[category research open, AMS 54]
theorem existsWeaklyFirstCountableCompactNotFirstCountable :
    ∃ (X : Type) (_ : TopologicalSpace X),
      WeaklyFirstCountableTopology X ∧ CompactSpace X ∧ T2Space X ∧
        ¬ FirstCountableTopology X := by
  sorry

/-- Under CH, such a space (for Problem 3 in [Ar2013]) exists as
constructed in [Ya1976] by Yakovlev. -/
@[category research solved, AMS 54]
theorem CH.existsWeaklyFirstCountableCompactNotFirstCountable
    [Fact (ℵ₁ = 𝔠)] :
    ∃ (X : Type) (_ : TopologicalSpace X),
      WeaklyFirstCountableTopology X ∧ CompactSpace X ∧ T2Space X ∧
        ¬ FirstCountableTopology X := by sorry

/-- Problem 4 in [Ar2013]: If a Tychonoff weakly first-countable space has countable
Souslin number, then does its cardinality not exceed the continuum? -/
@[category research open, question, AMS 54]
theorem cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber :
    ∀ (X : Type) (_ : TopologicalSpace X), T35Space X →
      WeaklyFirstCountableTopology X → HasCountableSouslinNumber X → #X ≤ 𝔠 := by
  sorry

end WeaklyFirstCountable
