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
# Jackson's conjecture on regular oriented graphs (1981)

An *oriented graph* is a directed graph obtained by orienting each edge of a simple undirected
graph (equivalently, a directed graph with no self-loops and no pairs of opposite arcs). It is
*$d$-regular* if every vertex has out-degree $d$ and in-degree $d$.

In 1981, Bill Jackson conjectured that every $d$-regular oriented graph on $n \le 4d + 1$
vertices ($d \ge 1$) contains a directed Hamiltonian cycle. The bound $4d + 1$ is sharp for every
$d \ge 1$, as shown by the disjoint union of two regular tournaments on $2d + 1$ vertices each.
Lo, Patel, and Yıldız (2025) proved the conjecture for all sufficiently large $n$, while the
general conjecture for all $n$ remains open.

*References:*
* [Ja81] Jackson, B. (1981). "Long paths and cycles in oriented graphs."
  *J. Graph Theory* 5(2), pp. 145--157.
* [LPY25] Lo, A., Patel, V. and Yıldız, M. A. (2025). "Cycle Partitions in Dense Regular Digraphs
  and Oriented Graphs." [arXiv:2309.11677](https://arxiv.org/abs/2309.11677)
-/

@[expose] public section

open Finset

namespace JacksonOrientedGraphConjecture

variable {V : Type*}

/-- A binary relation `adj` on `V` defines an **oriented graph** if it is asymmetric
(hence also irreflexive: no self-loops and no pairs of opposite arcs). -/
def IsOrientedGraph (adj : V → V → Prop) : Prop :=
  ∀ u v, adj u v → ¬ adj v u

/-- The out-degree of a vertex `v` in a finite directed graph. -/
def outDegree [Fintype V] (adj : V → V → Prop) [DecidableRel adj] (v : V) : ℕ :=
  (univ.filter (fun w => adj v w)).card

/-- The in-degree of a vertex `v` in a finite directed graph. -/
def inDegree [Fintype V] (adj : V → V → Prop) [DecidableRel adj] (v : V) : ℕ :=
  (univ.filter (fun u => adj u v)).card

/-- A finite directed graph is `d`-regular if every vertex has out-degree `d` and in-degree
`d`. -/
def IsRegular [Fintype V] (adj : V → V → Prop) [DecidableRel adj] (d : ℕ) : Prop :=
  ∀ v, outDegree adj v = d ∧ inDegree adj v = d

/-- A finite directed graph is **Hamiltonian** if it admits a directed Hamiltonian cycle visiting
every vertex once. -/
def IsHamiltonian [Fintype V] (adj : V → V → Prop) : Prop :=
  ∃ (hn : 0 < Fintype.card V) (f : Fin (Fintype.card V) ≃ V),
    ∀ i : Fin (Fintype.card V), adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ hn⟩)

/--
**Jackson's conjecture on regular oriented graphs (1981).**

For every $d \ge 1$, every $d$-regular oriented graph on $n \le 4d + 1$ vertices is Hamiltonian.
-/
@[category research open, AMS 5]
theorem jackson_oriented_graph_conjecture :
    ∀ {V : Type} [Fintype V] (adj : V → V → Prop) [DecidableRel adj] (d : ℕ),
      1 ≤ d → IsOrientedGraph adj → IsRegular adj d →
      Fintype.card V ≤ 4 * d + 1 → IsHamiltonian adj := by
  sorry

/-- Every nonempty `d`-regular oriented graph has at least `2 * d + 1` vertices, since for any
vertex `v`, the sets `{v}`, `N⁺(v)`, and `N⁻(v)` are pairwise disjoint. -/
@[category API, AMS 5]
theorem card_ge_two_mul_add_one [Fintype V] [DecidableEq V] [Nonempty V]
    (adj : V → V → Prop) [DecidableRel adj] (d : ℕ)
    (hori : IsOrientedGraph adj) (hreg : IsRegular adj d) :
    2 * d + 1 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let outN : Finset V := univ.filter (fun w => adj v w)
  let inN : Finset V := univ.filter (fun u => adj u v)
  have hv_out : v ∉ outN := by
    simp only [outN, mem_filter, mem_univ, true_and]
    exact fun h => hori v v h h
  have hv_in : v ∉ inN := by
    simp only [inN, mem_filter, mem_univ, true_and]
    exact fun h => hori v v h h
  have hdisj : Disjoint outN inN := by
    rw [disjoint_left]
    intro w hw_out hw_in
    simp only [outN, inN, mem_filter, mem_univ, true_and] at hw_out hw_in
    exact hori v w hw_out hw_in
  have hdisj_v : Disjoint ({v} : Finset V) (outN ∪ inN) := by
    rw [disjoint_singleton_left, mem_union]
    exact not_or.mpr ⟨hv_out, hv_in⟩
  have hsub : ({v} ∪ (outN ∪ inN)).card ≤ Fintype.card V := card_le_univ _
  rw [card_union_of_disjoint hdisj_v, card_union_of_disjoint hdisj, card_singleton] at hsub
  have h1 : outN.card = d := (hreg v).1
  have h2 : inN.card = d := (hreg v).2
  omega

/-- Concrete sanity check: the directed 3-cycle is a 1-regular oriented graph on 3 vertices and is
Hamiltonian. -/
@[category test, AMS 5]
theorem jackson_oriented_graph_conjecture.variants.cycle_three :
    let adj : Fin 3 → Fin 3 → Prop := fun i j => j.val = (i.val + 1) % 3
    IsOrientedGraph adj ∧ IsRegular adj 1 ∧ IsHamiltonian adj := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp_all
  · intro v
    fin_cases v <;> exact ⟨by decide, by decide⟩
  · refine ⟨by decide, Equiv.cast (by simp), fun i => ?_⟩
    fin_cases i <;> decide

/-- Concrete sanity check: the directed 5-cycle is a 1-regular oriented graph on 5 = 4(1) + 1
vertices and is Hamiltonian. -/
@[category test, AMS 5]
theorem jackson_oriented_graph_conjecture.variants.cycle_five :
    let adj : Fin 5 → Fin 5 → Prop := fun i j => j.val = (i.val + 1) % 5
    IsOrientedGraph adj ∧ IsRegular adj 1 ∧ IsHamiltonian adj := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp_all
  · intro v
    fin_cases v <;> exact ⟨by decide, by decide⟩
  · refine ⟨by decide, Equiv.cast (by simp), fun i => ?_⟩
    fin_cases i <;> decide

/-- **Sharpness of the `4d + 1` bound for every `d ≥ 1`.**

The disjoint union of two circulant regular tournaments on `2d + 1` vertices is a `d`-regular
oriented graph on `4d + 2` vertices that is not Hamiltonian. -/
@[category test, AMS 5]
theorem jackson_oriented_graph_conjecture.variants.sharpness (d : ℕ) (hd : 1 ≤ d) :
    ∃ (adj : (Fin (2 * d + 1) ⊕ Fin (2 * d + 1)) → (Fin (2 * d + 1) ⊕ Fin (2 * d + 1)) → Prop)
      (_ : DecidableRel adj),
      IsOrientedGraph adj ∧ IsRegular adj d ∧
      Fintype.card (Fin (2 * d + 1) ⊕ Fin (2 * d + 1)) = 4 * d + 2 ∧ ¬ IsHamiltonian adj := by
  let m : ℕ := 2 * d + 1
  have hm : 0 < m := by omega
  let tAdj : Fin m → Fin m → Prop := fun i j =>
    1 ≤ (j.val + m - i.val) % m ∧ (j.val + m - i.val) % m ≤ d
  let adj : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → Prop := fun u v =>
    match u, v with
    | Sum.inl i, Sum.inl j => tAdj i j
    | Sum.inr i, Sum.inr j => tAdj i j
    | _, _ => False
  let instT : DecidableRel tAdj := fun i j => inferInstanceAs (Decidable (_ ∧ _))
  let instA : DecidableRel adj := fun u v => by
    cases u <;> cases v
    · exact instT _ _
    · exact inferInstanceAs (Decidable False)
    · exact inferInstanceAs (Decidable False)
    · exact instT _ _
  have ht_ori : IsOrientedGraph tAdj := by
    intro i j ⟨h1, h2⟩ ⟨h3, h4⟩
    have hi : i.val < m := i.isLt
    have hj : j.val < m := j.isLt
    by_cases hle : i.val ≤ j.val
    · have hmod1 : (j.val + m - i.val) % m = j.val - i.val := by
        have : j.val + m - i.val = (j.val - i.val) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (i.val + m - j.val) % m = i.val + m - j.val :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have hmod1 : (j.val + m - i.val) % m = j.val + m - i.val :=
        Nat.mod_eq_of_lt (by omega)
      have hmod2 : (i.val + m - j.val) % m = i.val - j.val := by
        have : i.val + m - j.val = (i.val - j.val) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have ht_out : ∀ i : Fin m, (univ.filter (fun j => tAdj i j)).card = d := by
    intro i
    have hbij : (univ.filter (fun j => tAdj i j)).card = (Icc 1 d).card := by
      refine Finset.card_bij (fun j _ => (j.val + m - i.val) % m) ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_univ, true_and, mem_Icc] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ heq
        have h1 : j₁.val < m := j₁.isLt
        have h2 : j₂.val < m := j₂.isLt
        have hi : i.val < m := i.isLt
        ext
        by_cases c1 : i.val ≤ j₁.val <;> by_cases c2 : i.val ≤ j₂.val
        · have e1 : (j₁.val + m - i.val) % m = j₁.val - i.val := by
            have : j₁.val + m - i.val = (j₁.val - i.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have e2 : (j₂.val + m - i.val) % m = j₂.val - i.val := by
            have : j₂.val + m - i.val = (j₂.val - i.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have e1 : (j₁.val + m - i.val) % m = j₁.val - i.val := by
            have : j₁.val + m - i.val = (j₁.val - i.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have e2 : (j₂.val + m - i.val) % m = j₂.val + m - i.val :=
            Nat.mod_eq_of_lt (by omega)
          omega
        · have e1 : (j₁.val + m - i.val) % m = j₁.val + m - i.val :=
            Nat.mod_eq_of_lt (by omega)
          have e2 : (j₂.val + m - i.val) % m = j₂.val - i.val := by
            have : j₂.val + m - i.val = (j₂.val - i.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have e1 : (j₁.val + m - i.val) % m = j₁.val + m - i.val :=
            Nat.mod_eq_of_lt (by omega)
          have e2 : (j₂.val + m - i.val) % m = j₂.val + m - i.val :=
            Nat.mod_eq_of_lt (by omega)
          omega
      · intro k hk
        simp only [mem_Icc] at hk
        have hi : i.val < m := i.isLt
        have hmod : ((i.val + k) % m + m - i.val) % m = k := by
          by_cases hlt : i.val + k < m
          · rw [Nat.mod_eq_of_lt hlt]
            have : i.val + k + m - i.val = k + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hmod_ik : (i.val + k) % m = i.val + k - m := by
              have h1 : i.val + k = (i.val + k - m) + m := by omega
              conv_lhs => rw [h1]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod_ik]
            have : i.val + k - m + m - i.val = k := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
        refine ⟨⟨(i.val + k) % m, Nat.mod_lt _ hm⟩, ?_, hmod⟩
        simp only [mem_filter, mem_univ, true_and, tAdj]
        rw [hmod]
        exact hk
    rw [hbij, Nat.card_Icc]
    omega
  have ht_in : ∀ j : Fin m, (univ.filter (fun i => tAdj i j)).card = d := by
    intro j
    have hbij : (univ.filter (fun i => tAdj i j)).card = (Icc 1 d).card := by
      refine Finset.card_bij (fun i _ => (j.val + m - i.val) % m) ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_univ, true_and, mem_Icc] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ heq
        have h1 : i₁.val < m := i₁.isLt
        have h2 : i₂.val < m := i₂.isLt
        have hj : j.val < m := j.isLt
        ext
        by_cases c1 : i₁.val ≤ j.val <;> by_cases c2 : i₂.val ≤ j.val
        · have e1 : (j.val + m - i₁.val) % m = j.val - i₁.val := by
            have : j.val + m - i₁.val = (j.val - i₁.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have e2 : (j.val + m - i₂.val) % m = j.val - i₂.val := by
            have : j.val + m - i₂.val = (j.val - i₂.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have e1 : (j.val + m - i₁.val) % m = j.val - i₁.val := by
            have : j.val + m - i₁.val = (j.val - i₁.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have e2 : (j.val + m - i₂.val) % m = j.val + m - i₂.val :=
            Nat.mod_eq_of_lt (by omega)
          omega
        · have e1 : (j.val + m - i₁.val) % m = j.val + m - i₁.val :=
            Nat.mod_eq_of_lt (by omega)
          have e2 : (j.val + m - i₂.val) % m = j.val - i₂.val := by
            have : j.val + m - i₂.val = (j.val - i₂.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have e1 : (j.val + m - i₁.val) % m = j.val + m - i₁.val :=
            Nat.mod_eq_of_lt (by omega)
          have e2 : (j.val + m - i₂.val) % m = j.val + m - i₂.val :=
            Nat.mod_eq_of_lt (by omega)
          omega
      · intro k hk
        simp only [mem_Icc] at hk
        have hj : j.val < m := j.isLt
        have hmod : (j.val + m - (j.val + m - k) % m) % m = k := by
          by_cases hle : k ≤ j.val
          · have hmod_jk : (j.val + m - k) % m = j.val - k := by
              have h1 : j.val + m - k = (j.val - k) + m := by omega
              conv_lhs => rw [h1]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod_jk]
            have : j.val + m - (j.val - k) = k + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hmod_jk : (j.val + m - k) % m = j.val + m - k := Nat.mod_eq_of_lt (by omega)
            rw [hmod_jk]
            have : j.val + m - (j.val + m - k) = k := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
        refine ⟨⟨(j.val + m - k) % m, Nat.mod_lt _ hm⟩, ?_, hmod⟩
        simp only [mem_filter, mem_univ, true_and, tAdj]
        rw [hmod]
        exact hk
    rw [hbij, Nat.card_Icc]
    omega
  refine ⟨adj, instA, ?_, ?_, ?_, ?_⟩
  · intro u v huv hvu
    cases u <;> cases v <;> first | exact ht_ori _ _ huv hvu | exact huv
  · intro v
    cases v with
    | inl i =>
      constructor
      · change (univ.filter (fun w => adj (Sum.inl i) w)).card = d
        rw [← ht_out i]
        refine Finset.card_bij (fun w _ => match w with | Sum.inl j => j | Sum.inr _ => i) ?_ ?_ ?_
        · intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw ⊢
          cases w with
          | inl j => exact hw
          | inr _ => exact False.elim hw
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [mem_filter, mem_univ, true_and] at hw₁ hw₂
          cases w₁ <;> cases w₂
          · exact congrArg Sum.inl heq
          · exact False.elim hw₂
          · exact False.elim hw₁
          · exact False.elim hw₁
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          exact ⟨Sum.inl j, by simpa [adj] using hj, rfl⟩
      · change (univ.filter (fun u => adj u (Sum.inl i))).card = d
        rw [← ht_in i]
        refine Finset.card_bij (fun u _ => match u with | Sum.inl j => j | Sum.inr _ => i) ?_ ?_ ?_
        · intro u hu
          simp only [mem_filter, mem_univ, true_and] at hu ⊢
          cases u with
          | inl j => exact hu
          | inr _ => exact False.elim hu
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [mem_filter, mem_univ, true_and] at hu₁ hu₂
          cases u₁ <;> cases u₂
          · exact congrArg Sum.inl heq
          · exact False.elim hu₂
          · exact False.elim hu₁
          · exact False.elim hu₁
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          exact ⟨Sum.inl j, by simpa [adj] using hj, rfl⟩
    | inr i =>
      constructor
      · change (univ.filter (fun w => adj (Sum.inr i) w)).card = d
        rw [← ht_out i]
        refine Finset.card_bij (fun w _ => match w with | Sum.inl _ => i | Sum.inr j => j) ?_ ?_ ?_
        · intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw ⊢
          cases w with
          | inl _ => exact False.elim hw
          | inr j => exact hw
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [mem_filter, mem_univ, true_and] at hw₁ hw₂
          cases w₁ <;> cases w₂
          · exact False.elim hw₁
          · exact False.elim hw₁
          · exact False.elim hw₂
          · exact congrArg Sum.inr heq
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          exact ⟨Sum.inr j, by simpa [adj] using hj, rfl⟩
      · change (univ.filter (fun u => adj u (Sum.inr i))).card = d
        rw [← ht_in i]
        refine Finset.card_bij (fun u _ => match u with | Sum.inl _ => i | Sum.inr j => j) ?_ ?_ ?_
        · intro u hu
          simp only [mem_filter, mem_univ, true_and] at hu ⊢
          cases u with
          | inl _ => exact False.elim hu
          | inr j => exact hu
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [mem_filter, mem_univ, true_and] at hu₁ hu₂
          cases u₁ <;> cases u₂
          · exact False.elim hu₁
          · exact False.elim hu₁
          · exact False.elim hu₂
          · exact congrArg Sum.inr heq
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          exact ⟨Sum.inr j, by simpa [adj] using hj, rfl⟩
  · simp [Fintype.card_sum, Fintype.card_fin]
    omega
  · rintro ⟨hn, f, hf⟩
    have hstep : ∀ k (hk : k < Fintype.card (Fin m ⊕ Fin m)),
        (f ⟨0, hn⟩).isLeft = (f ⟨k, hk⟩).isLeft := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk' : k < Fintype.card (Fin m ⊕ Fin m) := Nat.lt_of_succ_lt hk
        have hadj := hf ⟨k, hk'⟩
        have hmod : (k + 1) % Fintype.card (Fin m ⊕ Fin m) = k + 1 := Nat.mod_eq_of_lt hk
        have hsame : (f ⟨k, hk'⟩).isLeft = (f ⟨k + 1, hk⟩).isLeft := by
          have hadj' : adj (f ⟨k, hk'⟩) (f ⟨k + 1, hk⟩) := by
            convert hadj using 2
            ext
            exact hmod.symm
          cases h1 : f ⟨k, hk'⟩ <;> cases h2 : f ⟨k + 1, hk⟩ <;> simp [adj, h1, h2] at hadj' ⊢
        exact (ih hk').trans hsame
    have h1 := hstep (f.symm (Sum.inl ⟨0, hm⟩)).val (f.symm (Sum.inl ⟨0, hm⟩)).isLt
    have h2 := hstep (f.symm (Sum.inr ⟨0, hm⟩)).val (f.symm (Sum.inr ⟨0, hm⟩)).isLt
    simp only [Fin.eta, Equiv.apply_symm_apply, Sum.isLeft_inl, Sum.isLeft_inr] at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)

end JacksonOrientedGraphConjecture
