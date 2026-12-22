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
# Kelly's conjecture on Hamilton decompositions of regular tournaments (1968)

A tournament on $n$ vertices is **regular** if every vertex has the same out-degree and in-degree,
which forces $n = 2k + 1$ to be odd with every vertex having out-degree and in-degree equal to $k$.
In 1968, Paul J. Kelly (recorded by Moon [Mo68]) conjectured that every regular tournament on
$2k + 1$ vertices can be decomposed into $k$ edge-disjoint directed Hamiltonian cycles.

Kühn and Osthus [KO13] proved the conjecture for all sufficiently large $k$ using their theory of
robust outexpanders, but the conjecture remains open for general $k$.

*References:*
* [Mo68] Moon, J. W. (1968). *Topics on Tournaments*. Holt, Rinehart and Winston, New York.
* [KO13] Kühn, D. and Osthus, D. (2013). "Hamilton decompositions of regular expanders: a proof of
  Kelly's conjecture for large tournaments." *Advances in Mathematics* 237, pp. 62--146.
  [arXiv:1202.6219](https://arxiv.org/abs/1202.6219)
-/

@[expose] public section

open Digraph

namespace KellyTournamentConjecture

/-- A finite digraph `G` is **`k`-regular** if every vertex has out-degree `k` and in-degree
`k`. -/
def IsRegular {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  (∀ v : V, (Finset.univ.filter fun u : V => G.Adj v u).card = k) ∧
  (∀ v : V, (Finset.univ.filter fun u : V => G.Adj u v).card = k)

/-- A digraph `G` on `2 * k + 1` vertices admits a **Hamilton decomposition** into `k`
edge-disjoint directed Hamiltonian cycles if there are `k` cyclic vertex orderings
`C : Fin k → (Fin (2 * k + 1) ≃ V)` such that every step `C j i → C j (i + 1)` is a directed
edge of `G`, and every directed edge of `G` appears in a unique cycle `C j`. -/
def HasHamiltonDecomposition {V : Type*} (G : Digraph V) (k : ℕ) : Prop :=
  ∃ C : Fin k → (Fin (2 * k + 1) ≃ V),
    (∀ (j : Fin k) (i : Fin (2 * k + 1)), G.Adj (C j i) (C j (i + 1))) ∧
    (∀ u v : V, G.Adj u v →
      ∃! j : Fin k, ∃ i : Fin (2 * k + 1), C j i = u ∧ C j (i + 1) = v)

/--
**Kelly's conjecture (1968).**

Every $k$-regular tournament on $2k + 1$ vertices can be decomposed into $k$ edge-disjoint directed
Hamiltonian cycles.
-/
@[category research open, AMS 5]
theorem kelly_tournament_conjecture :
    ∀ (k : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
      Fintype.card V = 2 * k + 1 →
      G.IsTournament →
      IsRegular G k →
      HasHamiltonDecomposition G k := by
  sorry

/-- Every `k`-regular tournament on a nonempty finite vertex set has exactly `2 * k + 1`
vertices. -/
@[category test, AMS 5]
theorem regular_tournament_card {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (ht : G.IsTournament) (hr : IsRegular G k) :
    Fintype.card V = 2 * k + 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  set outSet := Finset.univ.filter fun u : V => G.Adj v₀ u
  set inSet := Finset.univ.filter fun u : V => G.Adj u v₀
  have hdisj : Disjoint outSet inSet := by
    rw [Finset.disjoint_filter]
    intro u _ h1 h2
    have hne : u ≠ v₀ := fun heq => ht.1 v₀ (heq ▸ h1)
    exact ((ht.2 v₀ u hne.symm).mp h1) h2
  have hunion : outSet ∪ inSet = Finset.univ.erase v₀ := by
    ext u
    simp only [outSet, inSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (h | h) heq
      · exact ht.1 v₀ (heq ▸ h)
      · exact ht.1 v₀ (heq ▸ h)
    · intro hne
      by_cases h : G.Adj v₀ u
      · exact Or.inl h
      · exact Or.inr (not_not.mp ((ht.2 v₀ u hne.symm).not.mp h))
  have hcard : outSet.card + inSet.card = Fintype.card V - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ]
  have hout : outSet.card = k := hr.1 v₀
  have hin : inSet.card = k := hr.2 v₀
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- Base case $k = 0$: the unique tournament on $1$ vertex has no edges and decomposes into $0$
Hamiltonian cycles. -/
@[category test, AMS 5]
theorem kelly_tournament_conjecture_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 1) (ht : G.IsTournament) :
    HasHamiltonDecomposition G 0 := by
  refine ⟨fun j => j.elim0, fun j => j.elim0, fun u v huv => ?_⟩
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact (ht.1 u (Subsingleton.elim v u ▸ huv)).elim

/-- Base case $k = 1$: every $1$-regular tournament on $3$ vertices is a directed $3$-cycle and
admits a decomposition into $1$ Hamiltonian cycle. -/
@[category test, AMS 5]
theorem kelly_tournament_conjecture_one {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 3) (ht : G.IsTournament) (hr : IsRegular G 1) :
    HasHamiltonDecomposition G 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hout0 : (Finset.univ.filter fun u : V => G.Adj v₀ u).card = 1 := hr.1 v₀
  have hin0 : (Finset.univ.filter fun u : V => G.Adj u v₀).card = 1 := hr.2 v₀
  obtain ⟨v₁, hv₁_mem⟩ := Finset.card_eq_one.mp hout0
  obtain ⟨v₂, hv₂_mem⟩ := Finset.card_eq_one.mp hin0
  have h01 : G.Adj v₀ v₁ := by
    have : v₁ ∈ Finset.univ.filter fun u : V => G.Adj v₀ u := by rw [hv₁_mem]; simp
    exact (Finset.mem_filter.mp this).2
  have h20 : G.Adj v₂ v₀ := by
    have : v₂ ∈ Finset.univ.filter fun u : V => G.Adj u v₀ := by rw [hv₂_mem]; simp
    exact (Finset.mem_filter.mp this).2
  have hne01 : v₀ ≠ v₁ := fun h => ht.1 v₀ (h ▸ h01)
  have hne20 : v₂ ≠ v₀ := fun h => ht.1 v₀ (h ▸ h20)
  have hne12 : v₁ ≠ v₂ := fun h => ((ht.2 v₀ v₁ hne01).mp h01) (h ▸ h20)
  have h12 : G.Adj v₁ v₂ := by
    by_contra hnot
    have h21 : G.Adj v₂ v₁ := not_not.mp ((ht.2 v₁ v₂ hne12).not.mp hnot)
    have hsub : ({v₀, v₁} : Finset V) ⊆ Finset.univ.filter (fun u : V => G.Adj v₂ u) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h20⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne01, hr.1 v₂] at hle
    omega
  let f : Fin 3 → V := ![v₀, v₁, v₂]
  have hfinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    · exact (hne01 hab).elim
    · exact (hne20 hab.symm).elim
    · exact (hne01 hab.symm).elim
    · exact (hne12 hab).elim
    · exact (hne20 hab).elim
    · exact (hne12 hab.symm).elim
  have hfcard : Fintype.card (Fin 3) = Fintype.card V := by simp [hcard]
  let e : Fin 3 ≃ V := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hfcard⟩)
  refine ⟨fun _ => e, fun _ i => ?_, fun u v huv => ?_⟩
  · fin_cases i
    · exact h01
    · exact h12
    · exact h20
  · refine ⟨0, ?_, fun j _ => Subsingleton.elim j 0⟩
    obtain ⟨i, rfl⟩ := e.surjective u
    obtain ⟨j, rfl⟩ := e.surjective v
    fin_cases i <;> fin_cases j
    · exact (ht.1 _ huv).elim
    · exact ⟨0, rfl, rfl⟩
    · exact (((ht.2 v₂ v₀ hne20).mp h20) huv).elim
    · exact (((ht.2 v₀ v₁ hne01).mp h01) huv).elim
    · exact (ht.1 _ huv).elim
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact (((ht.2 v₁ v₂ hne12).mp h12) huv).elim
    · exact (ht.1 _ huv).elim

/-- The **cyclic regular tournament** on `2 * k + 1` vertices: vertex `u` beats vertex `v` iff
the cyclic distance `(v - u).val` lies in `{1, …, k}`. -/
def cyclicTournament (k : ℕ) : Digraph (Fin (2 * k + 1)) where
  Adj u v := 1 ≤ (v - u).val ∧ (v - u).val ≤ k

instance (k : ℕ) : DecidableRel (cyclicTournament k).Adj := by
  intro u v
  unfold cyclicTournament
  infer_instance

/-- The cyclic tournament on `2 * k + 1` vertices is indeed a tournament. -/
@[category test, AMS 5]
theorem cyclicTournament_isTournament (k : ℕ) : (cyclicTournament k).IsTournament := by
  constructor
  · intro v ⟨h1, _⟩
    simp at h1
  · intro u v hne
    have hpos1 : 1 ≤ (v - u).val :=
      Nat.pos_of_ne_zero fun h => hne (sub_eq_zero.mp (Fin.ext h)).symm
    have hpos2 : 1 ≤ (u - v).val :=
      Nat.pos_of_ne_zero fun h => hne (sub_eq_zero.mp (Fin.ext h))
    have hlt1 : (v - u).val < 2 * k + 1 := (v - u).isLt
    have hsum : (v - u).val + (u - v).val = 2 * k + 1 := by
      have hneg : u - v = -(v - u) := by abel
      rw [hneg, Fin.val_neg]
      split_ifs with h0
      · exact absurd h0 (sub_ne_zero.mpr hne.symm)
      · omega
    simp only [cyclicTournament]
    omega

/-- The cyclic regular tournament on $5$ vertices ($k = 2$) decomposes into $2$ edge-disjoint
Hamiltonian cycles (steps $+1$ and $+2$ modulo $5$). -/
@[category test, AMS 5]
theorem cyclicTournament_two_hasHamiltonDecomposition :
    HasHamiltonDecomposition (cyclicTournament 2) 2 := by
  let c0 : Fin 5 ≃ Fin 5 := Equiv.refl (Fin 5)
  let c1 : Fin 5 ≃ Fin 5 :=
    ⟨fun i => 2 * i, fun i => 3 * i, fun i => by fin_cases i <;> decide,
     fun i => by fin_cases i <;> decide⟩
  refine ⟨![c0, c1], by decide, fun u v huv => ?_⟩
  have hsub : v - u = 1 ∨ v - u = 2 := by
    rcases huv with ⟨h1, h2⟩
    have : (v - u).val = 1 ∨ (v - u).val = 2 := by omega
    rcases this with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hsub with h | h
  · refine ⟨0, ⟨u, rfl, ?_⟩, fun j ⟨i, hi1, hi2⟩ => ?_⟩
    · simp only [Matrix.cons_val_zero, c0, Equiv.refl_apply]
      rw [← h]; abel
    · fin_cases j
      · rfl
      · change 2 * i = u at hi1
        change 2 * (i + 1) = v at hi2
        have h2 : v - u = 2 := by rw [← hi1, ← hi2]; fin_cases i <;> decide
        rw [h] at h2
        exact absurd h2 (by decide)
  · refine ⟨1, ⟨3 * u, ?_, ?_⟩, fun j ⟨i, hi1, hi2⟩ => ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, c1, Equiv.coe_fn_mk]
      fin_cases u <;> decide
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, c1, Equiv.coe_fn_mk]
      have hv : v = u + 2 := by rw [← h]; abel
      rw [hv]
      fin_cases u <;> decide
    · fin_cases j
      · change i = u at hi1
        change i + 1 = v at hi2
        have h1 : v - u = 1 := by rw [← hi1, ← hi2]; fin_cases i <;> decide
        rw [h] at h1
        exact absurd h1 (by decide)
      · rfl

end KellyTournamentConjecture
