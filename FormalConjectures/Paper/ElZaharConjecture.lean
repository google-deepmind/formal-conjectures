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
# El-Zahar's conjecture on vertex-disjoint cycles (1984)

*References:*
* [EZ84] El-Zahar, M. H. (1984). "On circuits in graphs."
  *Discrete Math.* 50, pp. 227–230.
* [Di52] Dirac, G. A. (1952). "Some theorems on abstract graphs."
  *Proc. London Math. Soc.* (3) 2, pp. 69–81.
* [CH63] Corrádi, K. and Hajnal, A. (1963). "On the maximal number of independent circuits
  in a graph." *Acta Math. Acad. Sci. Hungar.* 14, pp. 423–439.
* [Ab98] Abbasi, S. (1998). *Spanning Subgraphs of Dense Graphs and a Combinatorial Problem
  on Strings.* Ph.D. thesis, Rutgers University.
* [KSS11] I. U. Khan, G. N. Sárközy and E. Szemerédi (2011). "A 'deregularized' proof of the
  El-Zahar conjecture for large graphs."
  [PDF](https://web.lums.edu.pk/~imdad/pdfs/papers/el-zahar-11-12-20.pdf)

El-Zahar [EZ84] conjectured that every simple graph $G$ on $n = n_1 + \cdots + n_k$
vertices ($n_i \ge 3$) with minimum degree $\delta(G) \ge \sum_{i=1}^k \lceil n_i / 2 \rceil$
contains $k$ vertex-disjoint cycles of lengths $n_1, \dots, n_k$ (a spanning 2-factor with
prescribed cycle lengths). The case $k = 1$ is Dirac's theorem [Di52], the case
$n_1 = \cdots = n_k = 3$ is the Corrádi–Hajnal theorem [CH63], and El-Zahar [EZ84] proved
$k = 2$. Abbasi [Ab98] proved the conjecture for sufficiently large $n$, while the full
conjecture for all finite $n$ remains open.
-/

@[expose] public section

open SimpleGraph

namespace ElZaharConjecture

/-- A simple graph `G` on `V` admits a **spanning cycle partition** of prescribed lengths
`lens : Fin k → ℕ` if there is a bijection `σ : (Σ i : Fin k, Fin (lens i)) ≃ V` such that
consecutive vertices around each cycle `i` are adjacent in `G`. When every `lens i ≥ 3`,
this is a spanning collection of `k` vertex-disjoint simple cycles of lengths `lens i`. -/
def HasCyclePartition {V : Type*} (G : SimpleGraph V) {k : ℕ} (lens : Fin k → ℕ) : Prop :=
  ∃ σ : (Σ i : Fin k, Fin (lens i)) ≃ V,
    ∀ (i : Fin k) (j : Fin (lens i)),
      G.Adj (σ ⟨i, j⟩)
        (σ ⟨i, ⟨(j.val + 1) % lens i, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩⟩)

/--
**El-Zahar's conjecture (1984).**

Let $G$ be a simple graph on $n = \sum_{i=1}^k n_i$ vertices with $n_i \ge 3$ for every $i$.
If every vertex of $G$ has degree at least $\sum_{i=1}^k \lceil n_i / 2 \rceil$, then $G$
contains $k$ vertex-disjoint cycles of lengths $n_1, \dots, n_k$.
-/
@[category research open, AMS 5]
theorem el_zahar_conjecture :
    ∀ (n k : ℕ) (lens : Fin k → ℕ),
      (∀ i, 3 ≤ lens i) →
      (∑ i : Fin k, lens i) = n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ v : Fin n, (∑ i : Fin k, (lens i + 1) / 2) ≤ G.degree v) →
        HasCyclePartition G lens := by
  sorry

/--
**Abbasi's theorem (1998): El-Zahar's conjecture for sufficiently large $n$.**

Abbasi [Ab98] proved using the Regularity Lemma and Blow-up Lemma that El-Zahar's conjecture
holds for all sufficiently large $n$.
-/
@[category research solved, AMS 5]
theorem el_zahar_conjecture.variants.abbasi :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (k : ℕ) (lens : Fin k → ℕ),
      (∀ i, 3 ≤ lens i) →
      (∑ i : Fin k, lens i) = n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ v : Fin n, (∑ i : Fin k, (lens i + 1) / 2) ≤ G.degree v) →
        HasCyclePartition G lens := by
  sorry

/-- Sanity check: the empty partition ($k = 0, n = 0$) holds vacuously. -/
@[category test, AMS 5]
theorem el_zahar_conjecture.variants.empty_partition
    (G : SimpleGraph (Fin 0)) :
    HasCyclePartition G (Fin.elim0 : Fin 0 → ℕ) :=
  ⟨Equiv.equivOfIsEmpty _ _, fun i => Fin.elim0 i⟩

/-- Sanity check: the complete graph $K_n$ admits a spanning cycle partition for any
prescribed cycle lengths $n_1, \dots, n_k \ge 3$ summing to $n$. -/
@[category test, AMS 5]
theorem el_zahar_conjecture.variants.complete_graph
    (n k : ℕ) (lens : Fin k → ℕ)
    (hlen : ∀ i, 3 ≤ lens i) (hsum : (∑ i : Fin k, lens i) = n) :
    HasCyclePartition (⊤ : SimpleGraph (Fin n)) lens := by
  have hcard : Fintype.card (Σ i : Fin k, Fin (lens i)) = Fintype.card (Fin n) := by
    simp [hsum]
  refine ⟨Fintype.equivOfCardEq hcard, fun i j => ?_⟩
  rw [SimpleGraph.top_adj]
  intro heq
  have hfin := (Fintype.equivOfCardEq hcard).injective heq
  have hval : j.val = (j.val + 1) % lens i := by
    have := eq_of_heq (Sigma.mk.inj hfin).2
    exact congrArg Fin.val this
  have h3 : 3 ≤ lens i := hlen i
  have hj : j.val < lens i := j.isLt
  by_cases hlt : j.val + 1 < lens i
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have hEq : j.val + 1 = lens i := by omega
    rw [hEq, Nat.mod_self] at hval
    omega

/-- Sanity check: for $k = 1$ and $n_1 = 3$, any simple graph on $3$ vertices with minimum
degree at least $\lceil 3 / 2 \rceil = 2$ has a spanning $3$-cycle. -/
@[category test, AMS 5]
theorem el_zahar_conjecture.variants.single_triangle
    (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin 3, 2 ≤ G.degree v) :
    HasCyclePartition G (fun _ : Fin 1 => 3) := by
  have hadj : ∀ u v : Fin 3, u ≠ v → G.Adj u v := by
    intro u v huv
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
      intro w hw
      rw [Finset.mem_erase]
      exact ⟨(G.ne_of_adj ((G.mem_neighborFinset u w).mp hw)).symm, Finset.mem_univ w⟩
    have hcard_le : (Finset.univ.erase u).card ≤ (G.neighborFinset u).card := by
      have herase : (Finset.univ.erase u).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      rw [herase]
      exact hdeg u
    have heq : G.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub hcard_le
    rw [← G.mem_neighborFinset, heq, Finset.mem_erase]
    exact ⟨huv.symm, Finset.mem_univ v⟩
  let σ : (Σ _ : Fin 1, Fin 3) ≃ Fin 3 :=
    { toFun := fun p => p.2
      invFun := fun v => ⟨0, v⟩
      left_inv := fun ⟨i, j⟩ => by
        fin_cases i
        rfl
      right_inv := fun _ => rfl }
  refine ⟨σ, fun i j => ?_⟩
  apply hadj
  intro h
  have hval : j.val = (j.val + 1) % 3 := congrArg Fin.val h
  have hj : j.val < 3 := j.isLt
  omega

/-- Sharpness of the degree bound: for $k = 2$ and $n_1 = n_2 = 3$ ($n = 6$), the complete
bipartite graph $K_{3,3}$ has every vertex of degree $3 = \sum_{i=1}^2 \lceil 3/2 \rceil - 1$,
yet admits no spanning partition into two vertex-disjoint triangles. -/
@[category test, AMS 5]
theorem el_zahar_conjecture.variants.sharpness_k33 :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj),
      (∀ v : Fin 6, G.degree v = (∑ _ : Fin 2, (3 + 1) / 2) - 1) ∧
      ¬ HasCyclePartition G (fun _ : Fin 2 => 3) := by
  let G : SimpleGraph (Fin 6) :=
    { Adj := fun u v => u.val / 3 ≠ v.val / 3
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  let inst : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (u.val / 3 ≠ v.val / 3))
  refine ⟨G, inst, ?_, ?_⟩
  · intro v
    fin_cases v <;> decide
  · rintro ⟨σ, hσ⟩
    have h01 : (σ ⟨0, 0⟩).val / 3 ≠ (σ ⟨0, 1⟩).val / 3 := by simpa using hσ 0 0
    have h12 : (σ ⟨0, 1⟩).val / 3 ≠ (σ ⟨0, 2⟩).val / 3 := by simpa using hσ 0 1
    have h20 : (σ ⟨0, 2⟩).val / 3 ≠ (σ ⟨0, 0⟩).val / 3 := by simpa using hσ 0 2
    have hb0 : (σ ⟨0, 0⟩).val < 6 := (σ ⟨0, 0⟩).isLt
    have hb1 : (σ ⟨0, 1⟩).val < 6 := (σ ⟨0, 1⟩).isLt
    have hb2 : (σ ⟨0, 2⟩).val < 6 := (σ ⟨0, 2⟩).isLt
    omega

end ElZaharConjecture
