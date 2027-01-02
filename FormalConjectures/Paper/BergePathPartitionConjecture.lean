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
# Berge's strong path partition conjecture

A path partition of a digraph is a partition of its vertices into directed paths. The $k$-norm of
a path partition is the sum of $\min(|P|, k)$ over its paths. A partition is $k$-optimal when its
$k$-norm is minimal. A $k$-colouring is a family of $k$ pairwise disjoint independent sets. It is
orthogonal to a path partition when every path meets exactly $\min(|P|, k)$ of those sets.

Berge conjectured that every $k$-optimal path partition has an orthogonal $k$-colouring. The case
$k = 1$ is the Gallai–Milgram theorem. Berger and Hartman proved the case $k = 2$. The conjecture
holds for acyclic digraphs by the Greene–Kleitman theorem, and for $k \ge \lambda - 3$, where
$\lambda$ is the number of vertices in a longest path. It remains open for general digraphs when
$3 \le k \le \lambda - 4$.

The conjecture implies Linial's inequality $\pi_k(D) \le \alpha_k(D)$. That numerical inequality
was proved in 2026. The orthogonality statement for every $k$-optimal partition is stronger and
remains open.

*References:*
* C. Berge, *$k$-optimal partitions of a directed graph*, European J. Combin. **3** (1982),
  97–101.
* E. Berger and I. Hartman, *Proof of Berge's strong path partition conjecture for $k = 2$*,
  European J. Combin. **29** (2008), 179–192.
* R. Aharoni and I. Hartman, *Berge's conjecture on directed path partitions — a survey*,
  Discrete Math. **306** (2006), 2498–2506.
* D. Herskovics, *Proof of Berge's path partition conjecture for $k \ge \lambda - 3$*,
  Discrete Appl. Math. **209** (2016), 137–143.
-/

@[expose] public section

open Finset

namespace BergePathPartitionConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A directed path is a nonempty list of distinct vertices in which each consecutive pair is an
arc. -/
@[category API, AMS 5]
def IsDipath (adj : V → V → Prop) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain adj

/-- A path partition is a finite set of directed paths whose vertex sets partition the vertex
set. -/
@[category API, AMS 5]
def IsPathPartition (adj : V → V → Prop) (P : Finset (List V)) : Prop :=
  (∀ p ∈ P, IsDipath adj p) ∧ ∀ v : V, ∃! p, p ∈ P ∧ v ∈ p

/-- The $k$-norm of a path partition. -/
@[category API, AMS 5]
def kNorm (k : ℕ) (P : Finset (List V)) : ℕ :=
  ∑ p ∈ P, min p.length k

/-- A path partition is $k$-optimal when its $k$-norm is minimal. -/
@[category API, AMS 5]
def IsKOptimal (adj : V → V → Prop) (k : ℕ) (P : Finset (List V)) : Prop :=
  IsPathPartition adj P ∧ ∀ Q, IsPathPartition adj Q → kNorm k P ≤ kNorm k Q

/-- An independent set contains no arc. -/
@[category API, AMS 5]
def IsIndependent (adj : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ adj u v

/-- A $k$-colouring is a family of $k$ pairwise disjoint independent sets. -/
@[category API, AMS 5]
def IsKColoring (adj : V → V → Prop) (k : ℕ) (C : Fin k → Finset V) : Prop :=
  (∀ i, IsIndependent adj (C i)) ∧ ∀ i j, i ≠ j → Disjoint (C i) (C j)

/-- The colour classes met by a path. -/
@[category API, AMS 5]
def colorsMet (k : ℕ) (C : Fin k → Finset V) (p : List V) : Finset (Fin k) :=
  univ.filter fun i => ∃ v ∈ p, v ∈ C i

/-- A $k$-colouring is orthogonal to a path partition when every path meets exactly
$\min(|p|, k)$ colour classes. -/
@[category API, AMS 5]
def IsOrthogonal {k : ℕ} (P : Finset (List V)) (C : Fin k → Finset V) : Prop :=
  ∀ p ∈ P, (colorsMet k C p).card = min p.length k

/--
**Berge's strong path partition conjecture (1982).**

For every finite loopless digraph, every positive integer $k$, and every $k$-optimal path
partition, there is a $k$-colouring orthogonal to that partition.
-/
@[category research open, AMS 5]
theorem berge_path_partition_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop),
      (∀ v, ¬ adj v v) → ∀ k, 1 ≤ k → ∀ P : Finset (List V),
        IsKOptimal adj k P → ∃ C : Fin k → Finset V,
          IsKColoring adj k C ∧ IsOrthogonal P C := by
  sorry

omit [Fintype V] in
/-- If a path is at least as long as `k` and the colouring is orthogonal, then the path meets
every colour class. -/
@[category test, AMS 5]
theorem isOrthogonal_meets_every_colour_of_le {k : ℕ} {P : Finset (List V)}
    {C : Fin k → Finset V} {p : List V}
    (horth : IsOrthogonal P C) (hp : p ∈ P) (hle : k ≤ p.length) :
    ∀ i : Fin k, ∃ v ∈ p, v ∈ C i := by
  have hcard : (colorsMet k C p).card = k := by
    simpa [min_eq_right hle] using horth p hp
  have hall : colorsMet k C p = univ :=
    eq_univ_of_card _ (by simp [hcard])
  intro i
  have : i ∈ colorsMet k C p := by simp [hall]
  simpa [colorsMet] using (mem_filter.mp this).2

omit [Fintype V] in
/-- If a path is no longer than `k` and the colouring is orthogonal, then every vertex of the
path is coloured. -/
@[category test, AMS 5]
theorem isOrthogonal_subset_biUnion_of_le {k : ℕ} {P : Finset (List V)}
    {C : Fin k → Finset V} {p : List V}
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (hnodup : p.Nodup)
    (horth : IsOrthogonal P C) (hp : p ∈ P) (hle : p.length ≤ k) :
    p.toFinset ⊆ univ.biUnion C := by
  classical
  have hcard : (colorsMet k C p).card = p.length := by
    simpa [min_eq_left hle] using horth p hp
  have hchoose : ∀ i ∈ colorsMet k C p, ∃ v, v ∈ p ∧ v ∈ C i := by
    intro i hi
    simpa [colorsMet] using (mem_filter.mp hi).2
  let g : {i // i ∈ colorsMet k C p} → V := fun i =>
    Classical.choose (hchoose i.1 i.2)
  have hg : ∀ i, g i ∈ p.toFinset ∩ univ.biUnion C := by
    intro i
    have hspec := Classical.choose_spec (hchoose i.1 i.2)
    refine mem_inter.mpr ⟨List.mem_toFinset.mpr hspec.1, ?_⟩
    exact mem_biUnion.mpr ⟨i.1, mem_univ _, hspec.2⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have hi := Classical.choose_spec (hchoose i.1 i.2)
    have hj := Classical.choose_spec (hchoose j.1 j.2)
    have hgi : g i ∈ C i.1 := hi.2
    have hgj : g j ∈ C j.1 := hj.2
    by_cases hij' : i.1 = j.1
    · exact Subtype.ext hij'
    · have hdis : Disjoint (C i.1) (C j.1) := hdisj i.1 j.1 hij'
      have : g i ∈ C j.1 := hij ▸ hgj
      exact (disjoint_left.mp hdis hgi this).elim
  have himage : (univ : Finset {i // i ∈ colorsMet k C p}).image g ⊆
      p.toFinset ∩ univ.biUnion C := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact hg i
  have hcount : p.length ≤ (p.toFinset ∩ univ.biUnion C).card := by
    have himg : ((univ : Finset {i // i ∈ colorsMet k C p}).image g).card =
        (colorsMet k C p).card := by
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
    have := card_le_card himage
    omega
  have hpath : p.toFinset.card = p.length := List.toFinset_card_of_nodup hnodup
  have hsub : p.toFinset ∩ univ.biUnion C ⊆ p.toFinset := inter_subset_left
  have heq : p.toFinset ∩ univ.biUnion C = p.toFinset :=
    eq_of_subset_of_card_le hsub (by
      have : (p.toFinset ∩ univ.biUnion C).card ≤ p.length := by
        simpa [hpath] using card_le_card hsub
      omega)
  intro v hv
  have : v ∈ p.toFinset ∩ univ.biUnion C := heq.symm ▸ hv
  exact (mem_inter.mp this).2

/-- The vertex sets of distinct paths in a path partition are disjoint, and their lengths sum to
the number of vertices. -/
@[category API, AMS 5]
lemma pathPartition_sum_length {adj : V → V → Prop} {P : Finset (List V)}
    (hP : IsPathPartition adj P) :
    ∑ p ∈ P, p.length = Fintype.card V := by
  have hnodup : ∀ p ∈ P, p.Nodup := fun p hp => (hP.1 p hp).2.1
  have hdisj : (P : Set (List V)).PairwiseDisjoint fun p => p.toFinset := by
    intro p hp q hq hpq
    refine disjoint_left.mpr ?_
    intro v hvp hvq
    obtain ⟨r, hr, huniq⟩ := hP.2 v
    have hp' : p = r := huniq p ⟨hp, List.mem_toFinset.mp hvp⟩
    have hq' : q = r := huniq q ⟨hq, List.mem_toFinset.mp hvq⟩
    exact hpq (hp'.trans hq'.symm)
  have hcover : P.biUnion (fun p => p.toFinset) = univ := by
    ext v
    constructor
    · intro _
      exact mem_univ _
    · intro _
      obtain ⟨p, hp, _⟩ := hP.2 v
      exact mem_biUnion.mpr ⟨p, hp.1, List.mem_toFinset.mpr hp.2⟩
  calc
    ∑ p ∈ P, p.length = ∑ p ∈ P, p.toFinset.card :=
      sum_congr rfl fun p hp => (List.toFinset_card_of_nodup (hnodup p hp)).symm
    _ = (P.biUnion fun p => p.toFinset).card := (card_biUnion hdisj).symm
    _ = Fintype.card V := by simp [hcover]

/-- The $k$-norm of a path partition is at most the number of vertices. -/
@[category test, AMS 5]
theorem kNorm_le_card {adj : V → V → Prop} {k : ℕ} {P : Finset (List V)}
    (hP : IsPathPartition adj P) :
    kNorm k P ≤ Fintype.card V := by
  have hle : kNorm k P ≤ ∑ p ∈ P, p.length :=
    sum_le_sum fun p _ => min_le_left _ _
  simpa [pathPartition_sum_length hP] using hle

/-- The directed $3$-cycle. -/
@[category API, AMS 5]
def cycle3Adj (i j : Fin 3) : Prop :=
  j = i + 1

instance : DecidableRel cycle3Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = _))

/-- The Hamiltonian path `0 → 1 → 2` of the directed $3$-cycle. -/
@[category API, AMS 5]
def cycle3Path : List (Fin 3) :=
  [0, 1, 2]

/-- The path `[0, 1, 2]` is a directed path of the directed $3$-cycle. -/
@[category API, AMS 5]
lemma cycle3Path_isDipath : IsDipath cycle3Adj cycle3Path := by
  refine ⟨by decide, by decide, ?_⟩
  simp [cycle3Path, cycle3Adj]

/-- The singleton partition consisting of `[0, 1, 2]` is a path partition of the directed
$3$-cycle. -/
@[category API, AMS 5]
lemma cycle3_isPathPartition :
    IsPathPartition cycle3Adj ({cycle3Path} : Finset (List (Fin 3))) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    have : p = cycle3Path := mem_singleton.mp hp
    simpa [this] using cycle3Path_isDipath
  · intro v
    refine ⟨cycle3Path, ⟨mem_singleton_self _, ?_⟩, ?_⟩
    · fin_cases v <;> simp [cycle3Path]
    · intro q hq
      exact mem_singleton.mp hq.1

/-- Every path partition of the directed $3$-cycle has $2$-norm at least $2$. -/
@[category API, AMS 5]
lemma cycle3_kNorm_two_ge {Q : Finset (List (Fin 3))}
    (hQ : IsPathPartition cycle3Adj Q) :
    2 ≤ kNorm 2 Q := by
  have hsum : ∑ p ∈ Q, p.length = 3 := by
    simpa using pathPartition_sum_length hQ
  by_cases hlong : ∃ p ∈ Q, 3 ≤ p.length
  · obtain ⟨p, hp, hlen⟩ := hlong
    have hmin : 2 ≤ min p.length 2 := by omega
    exact hmin.trans (single_le_sum (s := Q) (f := fun p => min p.length 2)
      (fun _ _ => Nat.zero_le _) hp)
  · have hshort : ∀ p ∈ Q, p.length ≤ 2 := by
      intro p hp
      have hle : p.length ≤ 3 := by
        have hnodup : p.Nodup := (hQ.1 p hp).2.1
        simpa using hnodup.length_le_card
      have : ¬ 3 ≤ p.length := fun h3 => hlong ⟨p, hp, h3⟩
      omega
    have hnorm : kNorm 2 Q = ∑ p ∈ Q, p.length :=
      sum_congr rfl fun p hp => min_eq_left (hshort p hp)
    have : kNorm 2 Q = 3 := hnorm.trans hsum
    omega

/-- The Hamiltonian path partition of the directed $3$-cycle is $2$-optimal. -/
@[category test, AMS 5]
theorem cycle3_isKOptimal :
    IsKOptimal cycle3Adj 2 ({cycle3Path} : Finset (List (Fin 3))) := by
  refine ⟨cycle3_isPathPartition, ?_⟩
  intro Q hQ
  have hnorm : kNorm 2 ({cycle3Path} : Finset (List (Fin 3))) = 2 := by
    simp [kNorm, cycle3Path]
  simpa [hnorm] using cycle3_kNorm_two_ge hQ

/-- The colouring `{0}` and `{1}` of the directed $3$-cycle. -/
@[category API, AMS 5]
def cycle3Coloring : Fin 2 → Finset (Fin 3) :=
  ![{0}, {1}]

/-- `{0}` and `{1}` form a $2$-colouring of the directed $3$-cycle. -/
@[category test, AMS 5]
theorem cycle3_isKColoring : IsKColoring cycle3Adj 2 cycle3Coloring := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> intro u hu v hv <;> fin_cases u <;> fin_cases v <;>
      simp [cycle3Coloring, cycle3Adj] at hu hv ⊢
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cycle3Coloring] at hij ⊢

/-- The colouring `{0}` and `{1}` is orthogonal to the Hamiltonian path of the directed
$3$-cycle. -/
@[category test, AMS 5]
theorem cycle3_isOrthogonal :
    IsOrthogonal ({cycle3Path} : Finset (List (Fin 3))) cycle3Coloring := by
  intro p hp
  have : p = cycle3Path := mem_singleton.mp hp
  subst this
  decide

end BergePathPartitionConjecture
