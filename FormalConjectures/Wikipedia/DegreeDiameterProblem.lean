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
# The degree–diameter problem

The *degree–diameter problem* asks for the largest number $n(d, k)$ of vertices in a finite simple
undirected graph of maximum degree at most $d$ and diameter at most $k$.

A breadth-first search from any vertex gives the *Moore bound*
$$n(d, k) \leq 1 + d \sum_{i=0}^{k-1} (d - 1)^i.$$
The bound is attained by the complete graphs $K_{d+1}$ (for $k = 1$) and by the odd cycles
$C_{2k+1}$ (for $d = 2$). Apart from these and the trivial case $d = 1$, the only known graphs
attaining the Moore bound are the Petersen graph ($d = 3$, $k = 2$) and the Hoffman–Singleton
graph ($d = 7$, $k = 2$); whether a Moore graph of degree $57$ and diameter $2$ exists is open.
The exact value of $n(d, k)$ is unknown for most pairs $(d, k)$.

*References:*
- [Wikipedia: Degree diameter problem](https://en.wikipedia.org/wiki/Degree_diameter_problem)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- M. Miller and J. Širáň, *Moore graphs and beyond: A survey of the degree/diameter problem*,
  Electronic Journal of Combinatorics, Dynamic Survey DS14 (2013).
-/

@[expose] public section

open SimpleGraph

namespace DegreeDiameterProblem

/-- A graph on `Fin n` with maximum degree at most `d` and extended diameter at most `k`. The
finite simple graphs on `Fin n`, for arbitrary `n`, represent all finite simple graphs. Since the
extended diameter of a disconnected graph is `⊤`, the bound `G.ediam ≤ k` also forces `G` to be
connected. -/
def IsDegreeDiameterBounded {n : ℕ} (G : SimpleGraph (Fin n)) (d k : ℕ) : Prop :=
  (∀ v, (G.neighborSet v).ncard ≤ d) ∧ G.ediam ≤ k

/-- The largest number $n(d, k)$ of vertices of a finite simple graph with maximum degree at most
$d$ and diameter at most $k$. -/
noncomputable def degreeDiameterMax (d k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ G : SimpleGraph (Fin n), IsDegreeDiameterBounded G d k}

/-- The Moore bound $1 + d \sum_{i=0}^{k-1} (d - 1)^i$. -/
def mooreBound (d k : ℕ) : ℕ := 1 + d * ∑ i ∈ Finset.range k, (d - 1) ^ i

/-- The answer to the degree–diameter problem. -/
def degree_diameter_problem.answer : ℕ → ℕ → ℕ := sorry

/--
**The degree–diameter problem.** What is the largest number $n(d, k)$ of vertices of a finite
simple undirected graph with maximum degree at most $d$ and diameter at most $k$?
-/
@[category research open, question value, AMS 5]
theorem degree_diameter_problem (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    degreeDiameterMax d k = degree_diameter_problem.answer d k := by
  sorry

/-- A graph of maximum degree at most `d` and diameter at most `k` has at most `mooreBound d k`
vertices. -/
@[category API, AMS 5]
theorem IsDegreeDiameterBounded.card_le_mooreBound {n d k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsDegreeDiameterBounded G d k) : n ≤ mooreBound d k := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  let v₀ : Fin n := ⟨0, hn⟩
  let L (i : ℕ) : Finset (Fin n) := Finset.univ.filter fun w => G.edist v₀ w = i
  have hdeg : ∀ u, (G.neighborFinset u).card ≤ d := fun u => by
    simpa [neighborFinset, Set.ncard_eq_toFinset_card'] using hG.1 u
  have hpred : ∀ j w, G.edist v₀ w = (j + 1 : ℕ) → ∃ u, G.Adj u w ∧ G.edist v₀ u = j := by
    intro j w hdw
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (by rw [hdw]; exact ENat.natCast_ne_top _)
    have hplen : p.reverse.length = j + 1 := by rw [Walk.length_reverse]; exact_mod_cast hp.trans hdw
    cases hr : p.reverse with
    | nil => simp [hr] at hplen
    | @cons _ u _ hwu q =>
      have hq : G.edist v₀ u ≤ j := by
        rw [SimpleGraph.edist_comm]
        exact (edist_le q).trans (by simp [hr] at hplen; exact_mod_cast hplen.le)
      have htri : G.edist v₀ w ≤ G.edist v₀ u + 1 :=
        (SimpleGraph.edist_triangle (G := G) (u := v₀) (v := u) (w := w)).trans
          (by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hwu.symm])
      refine ⟨u, hwu.symm, le_antisymm hq ?_⟩
      cases hu : G.edist v₀ u with
      | top => exact le_top
      | coe m => rw [hdw, hu] at htri; norm_cast at htri ⊢; omega
  have hLi : ∀ i, (L (i + 1)).card ≤ d * (d - 1) ^ i := by
    intro i; induction i with
    | zero =>
      refine (Finset.card_le_card (t := G.neighborFinset v₀) fun w hw => ?_).trans
        (by simpa using hdeg v₀)
      have hdw : G.edist v₀ w = (1 : ℕ) := (Finset.mem_filter.mp hw).2
      exact (mem_neighborFinset G v₀ w).mpr (edist_eq_one_iff_adj.mp (by simpa using hdw))
    | succ i ih =>
      have hsub : L (i + 2) ⊆
          (L (i + 1)).biUnion fun u => (G.neighborFinset u).filter (· ∈ L (i + 2)) := by
        intro w hw
        obtain ⟨u, huw, hdu⟩ := hpred (i + 1) w (Finset.mem_filter.mp hw).2
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdu⟩,
          Finset.mem_filter.mpr ⟨(mem_neighborFinset G u w).mpr huw, hw⟩⟩
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      have hsum : ∑ u ∈ L (i + 1), ((G.neighborFinset u).filter (· ∈ L (i + 2))).card ≤
          ∑ _u ∈ L (i + 1), (d - 1) := Finset.sum_le_sum fun u hu => by
        obtain ⟨u', hu'u, hdu'⟩ := hpred i u (Finset.mem_filter.mp hu).2
        refine (Finset.card_le_card (t := (G.neighborFinset u).erase u') fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => ?_, (Finset.mem_filter.mp hx).1⟩).trans ?_
        · have h2 := (Finset.mem_filter.mp hx).2; rw [h] at h2
          have h2' : G.edist v₀ u' = (i + 2 : ℕ) := (Finset.mem_filter.mp h2).2
          rw [hdu'] at h2'; norm_cast at h2'; omega
        · rw [Finset.card_erase_of_mem ((mem_neighborFinset G u u').mpr hu'u.symm)]
          exact Nat.sub_le_sub_right (hdeg u) 1
      calc _ ≤ (L (i + 1)).card * (d - 1) := by simpa using hsum
        _ ≤ d * (d - 1) ^ (i + 1) := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ ih
  have hL0 : (L 0).card ≤ 1 := by
    refine (Finset.card_le_card (t := {v₀}) fun w hw => ?_).trans (by simp)
    have h0 : G.edist v₀ w = 0 := by simpa [L] using (Finset.mem_filter.mp hw).2
    simp [edist_eq_zero_iff.mp h0]
  have hcov : (Finset.univ : Finset (Fin n)) ⊆ (Finset.range (k + 1)).biUnion L := fun w _ => by
    have hwle := (ediam_le_iff.mp hG.2) v₀ w
    cases h : G.edist v₀ w with
    | top => rw [h] at hwle; exact absurd hwle (by simp)
    | coe m =>
      rw [h] at hwle; have hmk : m ≤ k := by exact_mod_cast hwle
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
    _ ≤ ∑ i ∈ Finset.range (k + 1), (L i).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ = (L 0).card + ∑ i ∈ Finset.range k, (L (i + 1)).card := by
        rw [Finset.sum_range_succ', Nat.add_comm]
    _ ≤ 1 + ∑ i ∈ Finset.range k, d * (d - 1) ^ i :=
        Nat.add_le_add hL0 (Finset.sum_le_sum fun i _ => hLi i)
    _ = mooreBound d k := by rw [mooreBound, Finset.mul_sum]

/-- Every graph of maximum degree at most $d \ge 1$ and diameter at most $k$ has at most
`mooreBound d k` vertices. -/
@[category research solved, AMS 5]
theorem degreeDiameterMax_le_moore {d k : ℕ} (hd : 1 ≤ d) :
    degreeDiameterMax d k ≤ mooreBound d k := by
  have _ := hd
  exact csSup_le ⟨0, ⊥, fun v => v.elim0, by simp [ediam_le_iff]⟩ fun _ ⟨_, h⟩ => h.card_le_mooreBound

/-- For diameter $1$, the maximum order is $d + 1$, attained by $K_{d+1}$. -/
@[category research solved, AMS 5]
theorem degreeDiameterMax_one (d : ℕ) (hd : 1 ≤ d) : degreeDiameterMax d 1 = d + 1 := by
  refine le_antisymm ((degreeDiameterMax_le_moore hd).trans (by simp [mooreBound]; omega)) ?_
  refine le_csSup ⟨mooreBound d 1, fun _ ⟨_, h⟩ => h.card_le_mooreBound⟩ ⟨⊤, fun v => ?_, ?_⟩
  · have hsub : ((⊤ : SimpleGraph (Fin (d + 1))).neighborSet v) = {v}ᶜ := by ext w; simp [ne_comm]
    rw [hsub, Set.ncard_eq_toFinset_card']
    have : ({v}ᶜ : Set (Fin (d + 1))).toFinset = (Finset.univ : Finset (Fin (d + 1))).erase v := by
      ext w; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]; omega
  · rw [ediam_le_iff]; intro u v
    by_cases h : u = v
    · subst h; simp
    · exact (edist_le (Walk.cons h Walk.nil)).trans (by simp)

/-- For degree $2$, the maximum order is $2k + 1$, attained by the odd cycle $C_{2k+1}$. -/
@[category research solved, AMS 5]
theorem degreeDiameterMax_two (k : ℕ) (hk : 1 ≤ k) : degreeDiameterMax 2 k = 2 * k + 1 := by
  refine le_antisymm ((degreeDiameterMax_le_moore (by omega)).trans (by simp [mooreBound]; omega)) ?_
  let C : SimpleGraph (Fin (2 * k + 1)) :=
    { Adj := fun i j => (i.val + 1) % (2 * k + 1) = j.val ∨ (j.val + 1) % (2 * k + 1) = i.val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => by
        have hstep : (i.val + 1) % (2 * k + 1) ≠ i.val := by
          by_cases hi : i.val + 1 < 2 * k + 1
          · rw [Nat.mod_eq_of_lt hi]; omega
          · have heq : i.val + 1 = 2 * k + 1 := by omega
            rw [heq, Nat.mod_self]; omega
        rcases h with h | h <;> exact hstep h⟩ }
  refine le_csSup ⟨mooreBound 2 k, fun _ ⟨_, h⟩ => h.card_le_mooreBound⟩ ⟨C, fun v => ?_, ?_⟩
  · classical
    let n1 : Fin (2 * k + 1) := ⟨(v.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    let n2 : Fin (2 * k + 1) := ⟨(v.val + 2 * k) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    rw [Set.ncard_eq_toFinset_card']
    refine (Finset.card_le_card (t := {n1, n2}) fun w hw => ?_).trans Finset.card_le_two
    simp only [Set.mem_toFinset, mem_neighborSet, C] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, n1, n2]
    rcases hw with h | h
    · left; exact h.symm
    · right
      by_cases hw1 : w.val + 1 < 2 * k + 1
      · rw [Nat.mod_eq_of_lt hw1] at h
        have hv : v.val + 2 * k = w.val + (2 * k + 1) := by omega
        rw [hv, Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
      · have heq : w.val + 1 = 2 * k + 1 := by omega
        rw [heq, Nat.mod_self] at h
        rw [← h, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [ediam_le_iff]; intro u v
    let step (x : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
      ⟨(x.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    have hstep_val : ∀ (m : ℕ) (x : Fin (2 * k + 1)),
        (step^[m] x).val = (x.val + m) % (2 * k + 1) := by
      intro m; induction m with
      | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
      | succ m ih =>
        intro x; rw [Function.iterate_succ_apply']
        dsimp [step]; rw [ih x, Nat.mod_add_mod, Nat.add_assoc]
    have hstep_dist : ∀ (m : ℕ) (x : Fin (2 * k + 1)), C.edist x (step^[m] x) ≤ m := by
      intro m; induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x; rw [Function.iterate_succ_apply']
        have hadj : C.Adj (step^[m] x) (step (step^[m] x)) := Or.inl rfl
        calc C.edist x (step (step^[m] x))
            ≤ C.edist x (step^[m] x) + C.edist (step^[m] x) (step (step^[m] x)) :=
              SimpleGraph.edist_triangle
          _ ≤ (m : ℕ∞) + 1 := by
              rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; exact add_le_add (ih x) le_rfl
          _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    have hdir : ∀ x y : Fin (2 * k + 1), x.val ≤ y.val → C.edist x y ≤ k := by
      intro x y hxy
      by_cases hle : y.val - x.val ≤ k
      · have heq : step^[y.val - x.val] x = y := Fin.ext (by
          rw [hstep_val, Nat.add_sub_of_le hxy, Nat.mod_eq_of_lt y.isLt])
        rw [← heq]; exact (hstep_dist (y.val - x.val) x).trans (by exact_mod_cast hle)
      · have hle2 : 2 * k + 1 - (y.val - x.val) ≤ k := by omega
        have heq : step^[2 * k + 1 - (y.val - x.val)] y = x := Fin.ext (by
          rw [hstep_val, show y.val + (2 * k + 1 - (y.val - x.val)) = x.val + (2 * k + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])
        rw [SimpleGraph.edist_comm, ← heq]
        exact (hstep_dist (2 * k + 1 - (y.val - x.val)) y).trans (by exact_mod_cast hle2)
    rcases le_total u.val v.val with huv | hvu
    · exact hdir u v huv
    · rw [SimpleGraph.edist_comm]; exact hdir v u hvu

/-- For degree $3$ and diameter $2$, the maximum order is $10$, attained by the Petersen graph. -/
@[category research solved, AMS 5]
theorem degreeDiameterMax_three_two : degreeDiameterMax 3 2 = 10 := by
  refine le_antisymm ((degreeDiameterMax_le_moore (by omega)).trans (by decide : mooreBound 3 2 ≤ 10)) ?_
  let adjB : Fin 10 → Fin 10 → Bool := fun i j =>
    let a := i.val; let b := j.val
    (a < 5 && b < 5 && ((a + 1) % 5 == b || (b + 1) % 5 == a)) ||
    (5 ≤ a && 5 ≤ b && (((a - 5) + 2) % 5 == b - 5 || ((b - 5) + 2) % 5 == a - 5)) ||
    (a < 5 && b == a + 5) || (b < 5 && a == b + 5)
  let P : SimpleGraph (Fin 10) :=
    { Adj := fun i j => adjB i j = true
      symm := ⟨fun i j h => by revert i j h; decide⟩
      loopless := ⟨fun i h => by revert i h; decide⟩ }
  refine le_csSup ⟨mooreBound 3 2, fun _ ⟨_, h⟩ => h.card_le_mooreBound⟩ ⟨P, ?_, ?_⟩
  · intro v
    classical
    have hcard : (Finset.univ.filter fun w : Fin 10 => adjB v w = true).card ≤ 3 := by
      revert v; decide
    have hset : (P.neighborSet v).toFinset = Finset.univ.filter fun w : Fin 10 => adjB v w = true := by
      ext w; simp [P]
    rw [Set.ncard_eq_toFinset_card', hset]
    exact hcard
  · rw [ediam_le_iff]; intro u v
    have h2 : ∀ a b : Fin 10,
        a = b ∨ adjB a b = true ∨ ∃ w : Fin 10, adjB a w = true ∧ adjB w b = true := by decide
    rcases h2 u v with rfl | huv | ⟨w, huw, hwv⟩
    · simp
    · exact (edist_le (Walk.cons huv Walk.nil)).trans (by simp)
    · exact (edist_le (Walk.cons huw (Walk.cons hwv Walk.nil))).trans (by simp)

/-- The Moore bound for $d = 2$ is $2k + 1$. -/
@[category test, AMS 5]
theorem mooreBound_two (k : ℕ) : mooreBound 2 k = 2 * k + 1 := by
  simp [mooreBound]; omega

/-- The Moore bound for $d = 3$ and $k = 2$ is $10$. -/
@[category test, AMS 5]
theorem mooreBound_three_two : mooreBound 3 2 = 10 := by decide

/-- The complete graph $K_{d+1}$ has maximum degree $d$ and diameter at most $1$. -/
@[category test, AMS 5]
theorem isDegreeDiameterBounded_top (d : ℕ) :
    IsDegreeDiameterBounded (⊤ : SimpleGraph (Fin (d + 1))) d 1 := by
  refine ⟨fun v => ?_, ?_⟩
  · have hsub : ((⊤ : SimpleGraph (Fin (d + 1))).neighborSet v) = {v}ᶜ := by
      ext w; simp [ne_comm]
    rw [hsub, Set.ncard_eq_toFinset_card']
    have : ({v}ᶜ : Set (Fin (d + 1))).toFinset = (Finset.univ : Finset (Fin (d + 1))).erase v := by
      ext w; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    omega
  · rw [ediam_le_iff]
    intro u v
    by_cases h : u = v
    · subst h; simp
    · exact (edist_le (Walk.cons h Walk.nil)).trans (by simp)

end DegreeDiameterProblem
