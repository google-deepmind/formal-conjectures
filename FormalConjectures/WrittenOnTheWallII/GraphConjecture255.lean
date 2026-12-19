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
# Written on the Wall II - Conjecture 255

*References:*
- [E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
- [kiankyars/math, `OpenProblem/WOWII255.lean` (October 2026)](https://github.com/kiankyars/math/blob/44c055de24fb240a3a9d43fa562742de285bc3d5/OpenProblem/WOWII255.lean)
  gives the earliest public counterexample we know of, on eleven vertices, with a Lean proof,
  and reports that an exhaustive search finds none on at most ten vertices.
- [burgerge/wowii255-total-domination (November 2026)](https://github.com/burgerge/wowii255-total-domination/tree/8a5466568fee28639d82208e08eebab3e3751df6)
  proves in Lean that the least order of a counterexample is eleven and that the inequality
  with the constant $2$ replaced by $c$ holds for all connected graphs on at least two vertices
  exactly when $c \le 1$.
- [T. Newton, Minimum-order counterexamples to Graffiti.pc Conjecture 256 and sharp bounds for
  total domination (2026)](https://doi.org/10.5281/zenodo.24427699)
  proves the covering bound $n \le (\gamma_t(G) - 1) M(G)$ used below, for the sibling
  Conjecture 256.
- [A. Manrique de Lara Martín, Smallest counterexamples and unbounded families for Graffiti.pc
  Conjectures 108, 255, 382c and 393d (2026)](https://doi.org/10.5281/zenodo.24569378)
  classifies the counterexamples on eleven vertices and finds the best constant for each value
  of the total domination number.

The conjecture is false. Take a path $a - b - c$, four pairwise adjacent vertices
$x_1, \dots, x_4$ adjacent to $a$, four pairwise non-adjacent vertices $y_1, \dots, y_4$
adjacent to $c$, and the edges $x_i y_i$; there are no other edges. This graph has eleven
vertices. Every vertex has eccentricity two, so all eleven vertices are centers. Every edge $e$
has $|N(e)| = 7$. The set $\{a, b, c\}$ is a total dominating set, so $\gamma_t(G) \le 3$,
while the conjecture claims $\gamma_t(G) \ge 22/7$.

Write $n$ for the number of vertices, $M(G)$ for the maximum of $|N(e)|$ and $C$ for the set of
centers. A minimum total dominating set $D$ induces a graph without isolated vertices, so $D$
is covered by at most $\gamma_t(G) - 1$ edges with both ends in $D$, and every vertex lies in
$N(e)$ for one of them. Hence $|C| \le n \le (\gamma_t(G) - 1) M(G)$, so for graphs with
$\gamma_t(G) = t$ the inequality holds with the constant $2$ replaced by $t/(t-1)$. For $t = 2$
this is the conjectured constant. For $t \ge 3$ no larger constant works, so the constant $2$
fails for every $t \ge 3$.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture255

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The maximum of $|N(e)|$ over the edges $e = uv$ of $G$, where $N(e) = N(u) \cup N(v)$ is the
union of the open neighborhoods of the two ends (WOWII definition 28). Since $u$ and $v$ are
adjacent, both belong to $N(e)$, so closed neighborhoods give the same set. The value is `0`
for a graph without edges. -/
def maxEdgeNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).sup
    fun p => (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card

/--
WOWII [Conjecture 255](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
states that every simple connected graph $G$ satisfies
$\gamma_t(G) \ge 2|C| / \max \{|N(e)| : e \text{ an edge of } G\}$,
where $C$ is the set of centers of $G$.

Here $\gamma_t(G)$ is the total domination number, a center is a vertex of minimum
eccentricity, and $N(e)$ is the union of the open neighborhoods of the two ends of $e$.
The source writes the maximum of $\{N(e)\}$; since $N(e)$ is a set, this is read as the
maximum of $|N(e)|$. The statement is restricted to graphs with at least two vertices, so that
$G$ has an edge and a total dominating set.

The conjecture is false. The earliest counterexample we know of, on eleven vertices, is in
`kiankyars/math` (October 2026). The linked Palomar entry proves in Lean that the least order
of a counterexample is eleven (`WOWII255.smallest_counterexample_order`).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000011"]
theorem conjecture255 :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected →
        (2 * G.center.ncard : ℝ) / (maxEdgeNeighborhood G : ℝ) ≤ G.totalDominationNumber := by
  sorry

/--
The inequality of WOWII Conjecture 255 holds for every connected graph on at least two and at
most ten vertices. Together with the counterexample on eleven vertices, this shows that the
least order of a counterexample is eleven.

`kiankyars/math` reports an exhaustive computer search with this outcome.
`burgerge/wowii255-total-domination` proves the statement in Lean
(`WOWII255.bound_of_card_le_ten`), through the stronger bound $2n \le \gamma_t(G) M(G)$.
The linked Palomar entry registers its consequence `WOWII255.smallest_counterexample_order`.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000011"]
theorem conjecture255.variants.at_most_ten_vertices [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : Fintype.card V ≤ 10) :
    (2 * G.center.ncard : ℝ) / (maxEdgeNeighborhood G : ℝ) ≤ G.totalDominationNumber := by
  sorry

/--
A corrected form of WOWII Conjecture 255: every connected graph $G$ on at least two vertices
satisfies $|C| \le (\gamma_t(G) - 1) \cdot \max_e |N(e)|$. Such a graph has $\gamma_t(G) \ge 2$,
so the subtraction in `ℕ` is exact. For graphs with $\gamma_t(G) = t$ this is the conjectured
inequality with the constant $2$ replaced by $t/(t-1)$.

The proof is the covering argument of T. Newton for Conjecture 256, together with
$|C| \le n$.
-/
@[category research solved, AMS 5]
theorem conjecture255.variants.fixed_total_domination [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    G.center.ncard ≤ (G.totalDominationNumber - 1) * maxEdgeNeighborhood G := by
  have huniv_dom : G.IsTotalDominating (Finset.univ : Finset V) := fun v => by
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hG v w
    cases p with
    | nil => exact absurd rfl hvw
    | @cons _ u _ hadj _ => exact ⟨u, Finset.mem_coe.mpr (Finset.mem_univ u), hadj⟩
  have hne_set : {n | ∃ D : Finset V, G.IsTotalNDominatingSet n D}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, huniv_dom, Finset.card_univ⟩
  obtain ⟨D, hD_dom, hD_card⟩ := Nat.sInf_mem hne_set
  obtain ⟨u₀, hu₀D, -⟩ := hD_dom (Classical.arbitrary V)
  obtain ⟨v₀, hv₀D, huv₀⟩ := hD_dom u₀
  have hne₀ : u₀ ≠ v₀ := huv₀.ne
  choose f hfD hfadj using hD_dom
  let e : V → V × V := fun u => if u = u₀ then (u₀, v₀) else (u, f u)
  let E : Finset (V × V) := (D.erase v₀).image e
  have hE_adj : ∀ p ∈ E, G.Adj p.1 p.2 := by
    rintro p hp
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp
    dsimp only [e]
    split_ifs
    · exact huv₀
    · exact hfadj u
  have hcov : Finset.univ ⊆ E.biUnion fun p => G.neighborFinset p.1 ∪ G.neighborFinset p.2 := by
    intro v _
    rw [Finset.mem_biUnion]
    by_cases huv : f v = v₀
    · exact ⟨(u₀, v₀), Finset.mem_image.mpr ⟨u₀, Finset.mem_erase.mpr ⟨hne₀, hu₀D⟩, by simp [e]⟩,
        Finset.mem_union_right _ ((G.mem_neighborFinset _ _).mpr (huv ▸ (hfadj v).symm))⟩
    · refine ⟨e (f v), Finset.mem_image.mpr ⟨f v, Finset.mem_erase.mpr ⟨huv, hfD v⟩, rfl⟩,
        Finset.mem_union_left _ ((G.mem_neighborFinset _ _).mpr ?_)⟩
      have he1 : (e (f v)).1 = f v := by dsimp only [e]; split_ifs with h <;> simp [h]
      exact he1.symm ▸ (hfadj v).symm
  calc G.center.ncard ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Finset.univ.card := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Finset.card_univ]
    _ ≤ (E.biUnion fun p => G.neighborFinset p.1 ∪ G.neighborFinset p.2).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ p ∈ E, (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ E, maxEdgeNeighborhood G := Finset.sum_le_sum fun p hp =>
        Finset.le_sup (f := fun q : V × V => (G.neighborFinset q.1 ∪ G.neighborFinset q.2).card)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hE_adj p hp⟩)
    _ = E.card * maxEdgeNeighborhood G := by simp
    _ ≤ (D.card - 1) * maxEdgeNeighborhood G := Nat.mul_le_mul_right _ <|
        (Finset.card_image_le).trans (by rw [Finset.card_erase_of_mem hv₀D])
    _ = (G.totalDominationNumber - 1) * maxEdgeNeighborhood G := by rw [hD_card]; rfl

/--
The constant $t/(t-1)$ of `conjecture255.variants.fixed_total_domination` is best possible
for every $t \ge 2$: for every $c > t/(t-1)$ there is a connected graph $G$ with
$\gamma_t(G) = t$ and $\gamma_t(G) \cdot \max_e |N(e)| < c\,|C|$.

For $t = 2$ the graph $K_2$ works. For $t \ge 3$ the graphs $F(t-1, s)$ of A. Manrique de Lara
Martín (2026), for $s$ large, have diameter two, every vertex a center, and $\gamma_t = t$.
-/
@[category research solved, AMS 5]
theorem conjecture255.variants.fixed_total_domination_sharp
    (t : ℕ) (ht : 2 ≤ t) (c : ℝ) (hc : (t : ℝ) / ((t : ℝ) - 1) < c) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.Connected ∧ G.totalDominationNumber = t ∧
        (t * maxEdgeNeighborhood G : ℝ) < c * G.center.ncard := by
  by_cases ht2 : t = 2
  · subst ht2
    refine ⟨Fin 2, inferInstance, inferInstance, ⊤, inferInstance,
      SimpleGraph.connected_top, ?_, ?_⟩
    · refine le_antisymm ?_ ?_
      · exact Nat.sInf_le
          ⟨Finset.univ, fun v => ⟨1 - v, Finset.mem_univ _, by fin_cases v <;> decide⟩, by simp⟩
      · refine le_csInf
          ⟨2, Finset.univ, fun v => ⟨1 - v, Finset.mem_univ _, by fin_cases v <;> decide⟩,
            by simp⟩ ?_
        rintro n ⟨D, hD, rfl⟩
        have h0 : (0 : Fin 2) ∈ D := by
          obtain ⟨w, hw, hadj⟩ := hD 1; fin_cases w <;> simp_all
        have h1 : (1 : Fin 2) ∈ D := by
          obtain ⟨w, hw, hadj⟩ := hD 0; fin_cases w <;> simp_all
        have hsub : ({0, 1} : Finset (Fin 2)) ⊆ D := by intro x hx; fin_cases x <;> assumption
        exact le_trans (by decide : 2 ≤ ({0, 1} : Finset (Fin 2)).card) (Finset.card_le_card hsub)
    · have hM : maxEdgeNeighborhood (⊤ : SimpleGraph (Fin 2)) = 2 := by decide
      have hC : (⊤ : SimpleGraph (Fin 2)).center.ncard = 2 := by
        rw [SimpleGraph.center_eq_univ_iff_radius_eq_ediam.mpr (by simp), Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [hM, hC]; norm_num at hc ⊢; linarith
  · have hk2 : 2 ≤ t - 1 := by omega
    set k := t - 1
    have hkt : k + 1 = t := by omega
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hδ : 0 < c * (k : ℝ) - (t : ℝ) := by
      have h1 : (t : ℝ) - 1 = (k : ℝ) := by
        have : (k : ℝ) + 1 = (t : ℝ) := by exact_mod_cast hkt
        linarith
      rw [h1, div_lt_iff₀ hkpos] at hc; linarith
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((t : ℝ) * (2 * (k : ℝ) + 2) / (c * (k : ℝ) - (t : ℝ)))
    let m := max m₀ (2 * k + 1)
    have hm_ge : 2 * k + 1 ≤ m := le_max_right _ _
    have hm_gt : (t : ℝ) * (2 * (k : ℝ) + 2) / (c * (k : ℝ) - (t : ℝ)) < (m : ℝ) :=
      lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_left m₀ (2 * k + 1))
    let V := Option (Fin k ⊕ (Fin k × Fin m × Fin m))
    let adj : V → V → Prop
      | none, some (Sum.inl _) => True
      | some (Sum.inl _), none => True
      | some (Sum.inl i), some (Sum.inr (i', _, _)) => i = i'
      | some (Sum.inr (i', _, _)), some (Sum.inl i) => i = i'
      | some (Sum.inr (i₁, r₁, c₁)), some (Sum.inr (i₂, r₂, c₂)) =>
          (i₁, r₁, c₁) ≠ (i₂, r₂, c₂) ∧ (r₁ = r₂ ∨ c₁ = c₂)
      | _, _ => False
    have hadj_symm : Std.Symm adj := ⟨by
      rintro (_ | _ | ⟨_, _, _⟩) (_ | _ | ⟨_, _, _⟩) h <;> simp only [adj] at h ⊢
      · exact h
      · exact h
      · exact ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
    have hadj_loop : Std.Irrefl adj := ⟨by rintro (_ | _ | ⟨_, _, _⟩) h <;> simp [adj] at h⟩
    let G : SimpleGraph V := ⟨adj, hadj_symm, hadj_loop⟩
    let _ : DecidableRel G.Adj := fun u v => by
      dsimp only [G, adj]
      cases u with
      | none => cases v with
        | none => exact inferInstanceAs (Decidable False)
        | some v => cases v <;> infer_instance
      | some u => cases u with
        | inl i => cases v with
          | none => exact inferInstanceAs (Decidable True)
          | some v => cases v <;> infer_instance
        | inr p => cases v with
          | none => exact inferInstanceAs (Decidable False)
          | some v => cases v <;> infer_instance
    have hdist2 : ∀ u v : V, G.edist u v ≤ 2 := by
      have h2step : ∀ u w v : V, G.Adj u w → G.Adj w v → G.edist u v ≤ 2 := fun u w v h1 h2 =>
        SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
      have h1step : ∀ u v : V, G.Adj u v → G.edist u v ≤ 2 := fun u v h =>
        (SimpleGraph.edist_le (SimpleGraph.Walk.cons h .nil)).trans (by norm_num)
      intro u v
      by_cases huv : u = v
      · subst huv; simp
      rcases u with _ | i | ⟨i₁, r₁, c₁⟩ <;> rcases v with _ | j | ⟨i₂, r₂, c₂⟩
      · exact absurd rfl huv
      · exact h1step _ _ trivial
      · exact h2step _ (some (Sum.inl i₂)) _ trivial rfl
      · exact h1step _ _ trivial
      · exact h2step _ none _ trivial trivial
      · by_cases hij : i = i₂
        · exact h1step _ _ hij
        · exact h2step _ (some (Sum.inr (i, r₂, c₂))) _ rfl ⟨by simp [hij], Or.inl rfl⟩
      · exact h2step _ (some (Sum.inl i₁)) _ rfl trivial
      · by_cases hij : i₁ = j
        · exact h1step _ _ hij.symm
        · exact h2step _ (some (Sum.inr (j, r₁, c₁))) _ ⟨by simp [hij], Or.inl rfl⟩ rfl
      · by_cases hrc : r₁ = r₂ ∨ c₁ = c₂
        · exact h1step _ _ ⟨by intro h; apply huv; rw [h], hrc⟩
        · push Not at hrc
          exact h2step _ (some (Sum.inr (i₁, r₁, c₂))) _
            ⟨by simp [hrc.2], Or.inl rfl⟩ ⟨by simp [hrc.1], Or.inr rfl⟩
    have hconn : G.Connected := by
      refine ⟨fun u v => ?_⟩
      exact SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) (hdist2 u v))
    have hecc : ∀ u : V, G.eccent u = 2 := by
      intro u
      refine le_antisymm (iSup_le fun v => hdist2 u v) ?_
      have hnonadj : ∃ v : V, u ≠ v ∧ ¬ G.Adj u v := by
        rcases u with _ | i | ⟨i, r, c⟩
        · exact ⟨some (Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)), by simp, id⟩
        · by_cases hi0 : i.1 = 0
          · refine ⟨some (Sum.inl ⟨1, by omega⟩), ?_, id⟩
            intro h
            have : i.1 = 1 := by
              injection h with h'; injection h' with h''; exact congrArg Fin.val h''
            omega
          · refine ⟨some (Sum.inl ⟨0, by omega⟩), ?_, id⟩
            intro h
            have : i.1 = 0 := by
              injection h with h'; injection h' with h''; exact congrArg Fin.val h''
            omega
        · exact ⟨none, by simp, id⟩
      obtain ⟨v, hne, hna⟩ := hnonadj
      refine le_trans ?_ (le_iSup (fun v => G.edist u v) v)
      have h0 : G.edist u v ≠ 0 := SimpleGraph.edist_eq_zero_iff.ne.mpr hne
      have h1 : G.edist u v ≠ 1 := fun h => hna (SimpleGraph.edist_eq_one_iff_adj.mp h)
      rcases h : G.edist u v with _ | n
      · exact le_top
      · have hn0 : n ≠ 0 := fun h' => h0 (by rw [h, h']; rfl)
        have hn1 : n ≠ 1 := fun h' => h1 (by rw [h, h']; rfl)
        exact Nat.cast_le.mpr (by omega : 2 ≤ n)
    have hcenter : G.center.ncard = Fintype.card V := by
      have huniv : G.center = Set.univ := by
        ext u; simp only [SimpleGraph.mem_center_iff, SimpleGraph.radius, hecc, ciInf_const,
          Set.mem_univ]
      rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hdom : G.totalDominationNumber = t := by
      let D₀ : Finset V := insert none (Finset.univ.image fun i : Fin k => some (Sum.inl i))
      have hD₀_tot : G.IsTotalDominating (D₀ : Set V) := by
        rintro (_ | i | ⟨i, _, _⟩)
        · exact ⟨some (Sum.inl ⟨0, by omega⟩), by simp [D₀], trivial⟩
        · exact ⟨none, by simp [D₀], trivial⟩
        · exact ⟨some (Sum.inl i), by simp [D₀], rfl⟩
      have hD₀_card : D₀.card = t := by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
          (fun _ _ h => by injection h with h'; injection h'), Finset.card_univ,
          Fintype.card_fin]; omega
      refine le_antisymm (Nat.sInf_le ⟨D₀, hD₀_tot, hD₀_card⟩)
        (le_csInf ⟨t, D₀, hD₀_tot, hD₀_card⟩ ?_)
      rintro n ⟨D, hD, rfl⟩
      by_contra hlt; push Not at hlt
      have hDk : D.card ≤ k := by omega
      by_cases hall : ∀ i : Fin k, some (Sum.inl i) ∈ D
      · let sp : Finset V := Finset.univ.image fun i : Fin k => some (Sum.inl i)
        have hsub : sp ⊆ D := by
          intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hall i
        have hsp_card : sp.card = k := by
          rw [Finset.card_image_of_injective _
            (fun _ _ h => by injection h with h'; injection h'), Finset.card_univ,
            Fintype.card_fin]
        have hEq : sp = D := Finset.eq_of_subset_of_card_le hsub (by omega)
        obtain ⟨w, hw, hadj⟩ := hD (some (Sum.inl ⟨0, by omega⟩))
        rw [Finset.mem_coe, ← hEq] at hw
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
        exact hadj
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        let rows : Finset (Fin m) := D.biUnion fun v => match v with
          | some (Sum.inr (_, r, _)) => {r}
          | _ => ∅
        let cols : Finset (Fin m) := D.biUnion fun v => match v with
          | some (Sum.inr (_, _, c)) => {c}
          | _ => ∅
        have hrcard : rows.card < (Finset.univ : Finset (Fin m)).card := by
          have h1 : rows.card ≤ ∑ v ∈ D, (match v with
              | some (Sum.inr (_, r, _)) => ({r} : Finset (Fin m))
              | _ => ∅).card := Finset.card_biUnion_le
          have h2 : ∑ v ∈ D, (match v with
              | some (Sum.inr (_, r, _)) => ({r} : Finset (Fin m))
              | _ => ∅).card ≤ ∑ _v ∈ D, 1 := Finset.sum_le_sum fun v _ => by
            rcases v with _ | _ | ⟨_, _, _⟩ <;> simp
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
            Fintype.card_fin] at h2 ⊢
          omega
        have hccard : cols.card < (Finset.univ : Finset (Fin m)).card := by
          have h1 : cols.card ≤ ∑ v ∈ D, (match v with
              | some (Sum.inr (_, _, c)) => ({c} : Finset (Fin m))
              | _ => ∅).card := Finset.card_biUnion_le
          have h2 : ∑ v ∈ D, (match v with
              | some (Sum.inr (_, _, c)) => ({c} : Finset (Fin m))
              | _ => ∅).card ≤ ∑ _v ∈ D, 1 := Finset.sum_le_sum fun v _ => by
            rcases v with _ | _ | ⟨_, _, _⟩ <;> simp
          simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
            Fintype.card_fin] at h2 ⊢
          omega
        obtain ⟨r₀, -, hr₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hrcard
        obtain ⟨c₀, -, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hccard
        obtain ⟨w, hw, hadj⟩ := hD (some (Sum.inr (i₀, r₀, c₀)))
        rw [Finset.mem_coe] at hw
        rcases w with _ | j | ⟨j, r, c⟩
        · exact hadj
        · dsimp only [G, adj] at hadj; subst hadj; exact hi₀ hw
        · dsimp only [G, adj] at hadj
          rcases hadj.2 with rfl | rfl
          · exact hr₀ (Finset.mem_biUnion.mpr ⟨some (Sum.inr (j, r₀, c)), hw, by simp⟩)
          · exact hc₀ (Finset.mem_biUnion.mpr ⟨some (Sum.inr (j, r, c₀)), hw, by simp⟩)
    have hM_le : maxEdgeNeighborhood G ≤ m ^ 2 + 2 * k * m + 2 := by
      have hdeg_none : (G.neighborFinset none).card ≤ k := by
        calc (G.neighborFinset none).card
            ≤ (Finset.univ.image fun i : Fin k => (some (Sum.inl i) : V)).card := by
              refine Finset.card_le_card fun v hv => ?_
              rw [SimpleGraph.mem_neighborFinset] at hv
              rcases v with _ | i | ⟨_, _, _⟩
              · exact absurd hv id
              · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
              · exact absurd hv id
          _ ≤ k := (Finset.card_image_le).trans (by simp)
      have hdeg_sp : ∀ i : Fin k, (G.neighborFinset (some (Sum.inl i))).card ≤ 1 + m ^ 2 := by
        intro i
        calc (G.neighborFinset (some (Sum.inl i))).card
            ≤ (insert (none : V) (Finset.univ.image fun p : Fin m × Fin m =>
                (some (Sum.inr (i, p.1, p.2)) : V))).card := by
              refine Finset.card_le_card fun v hv => ?_
              rw [SimpleGraph.mem_neighborFinset] at hv
              rcases v with _ | j | ⟨j, r, c⟩
              · exact Finset.mem_insert_self _ _
              · exact absurd hv id
              · dsimp only [G, adj] at hv; subst hv
                exact Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨(r, c), Finset.mem_univ _, rfl⟩)
          _ ≤ (Finset.univ.image fun p : Fin m × Fin m =>
                (some (Sum.inr (i, p.1, p.2)) : V)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 1 + m ^ 2 := by
              have hle : (Finset.univ.image fun p : Fin m × Fin m =>
                (some (Sum.inr (i, p.1, p.2)) : V)).card ≤ m ^ 2 :=
                (Finset.card_image_le).trans (by simp [sq])
              omega
      have hdeg_lf : ∀ (i : Fin k) (r c : Fin m),
          (G.neighborFinset (some (Sum.inr (i, r, c)))).card ≤ 1 + 2 * k * m := by
        intro i r c
        let Rset : Finset V := Finset.univ.image fun p : Fin k × Fin m =>
          some (Sum.inr (p.1, r, p.2))
        let Cset : Finset V := Finset.univ.image fun p : Fin k × Fin m =>
          some (Sum.inr (p.1, p.2, c))
        calc (G.neighborFinset (some (Sum.inr (i, r, c)))).card
            ≤ (insert (some (Sum.inl i) : V) (Rset ∪ Cset)).card := by
              refine Finset.card_le_card fun v hv => ?_
              rw [SimpleGraph.mem_neighborFinset] at hv
              rcases v with _ | j | ⟨j, r', c'⟩
              · exact absurd hv id
              · dsimp only [G, adj] at hv; subst hv; exact Finset.mem_insert_self _ _
              · dsimp only [G, adj] at hv
                refine Finset.mem_insert_of_mem ?_
                rcases hv.2 with rfl | rfl
                · exact Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨(j, c'), Finset.mem_univ _, rfl⟩)
                · exact Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨(j, r'), Finset.mem_univ _, rfl⟩)
          _ ≤ (Rset ∪ Cset).card + 1 := Finset.card_insert_le _ _
          _ ≤ (Rset.card + Cset.card) + 1 := by gcongr; exact Finset.card_union_le _ _
          _ ≤ (k * m + k * m) + 1 := by
              gcongr
              · exact (Finset.card_image_le).trans (by simp)
              · exact (Finset.card_image_le).trans (by simp)
          _ = 1 + 2 * k * m := by ring
      refine Finset.sup_le fun p hp => ?_
      have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
      refine (Finset.card_union_le _ _).trans ?_
      rcases hp1 : p.1 with _ | i | ⟨i, r, c⟩ <;> rcases hp2 : p.2 with _ | j | ⟨j, r', c'⟩
      · rw [hp1, hp2] at hadj; exact absurd hadj id
      · have := hdeg_none; have := hdeg_sp j; nlinarith
      · rw [hp1, hp2] at hadj; exact absurd hadj id
      · have := hdeg_sp i; have := hdeg_none; nlinarith
      · rw [hp1, hp2] at hadj; exact absurd hadj id
      · have := hdeg_sp i; have := hdeg_lf j r' c'; omega
      · rw [hp1, hp2] at hadj; exact absurd hadj id
      · have := hdeg_lf i r c; have := hdeg_sp j; omega
      · have := hdeg_lf i r c; have := hdeg_lf j r' c'; nlinarith
    refine ⟨V, inferInstance, inferInstance, G, inferInstance, hconn, hdom, ?_⟩
    have hcardV : k * m ^ 2 ≤ Fintype.card V := by
      simp [V, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, sq]; omega
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hM_r : (maxEdgeNeighborhood G : ℝ) ≤ (m : ℝ) ^ 2 + 2 * (k : ℝ) * (m : ℝ) + 2 := by
      exact_mod_cast hM_le
    have hC_r : (k : ℝ) * (m : ℝ) ^ 2 ≤ (G.center.ncard : ℝ) := by
      rw [hcenter]; exact_mod_cast hcardV
    have hstep : (t : ℝ) * (2 * (k : ℝ) + 2) < (m : ℝ) * (c * (k : ℝ) - (t : ℝ)) :=
      (div_lt_iff₀ hδ).mp hm_gt
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have htm : (t : ℝ) * (2 * (k : ℝ) * (m : ℝ) + 2) < (c * (k : ℝ) - (t : ℝ)) * (m : ℝ) ^ 2 := by
      have h1 : (t : ℝ) * (2 * (k : ℝ) * (m : ℝ) + 2) ≤ (t : ℝ) * (2 * (k : ℝ) + 2) * (m : ℝ) := by
        nlinarith
      nlinarith
    have hcpos : (0 : ℝ) < c := by
      have htm1 : (0 : ℝ) < (t : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        linarith
      have : (0 : ℝ) < (t : ℝ) / ((t : ℝ) - 1) := div_pos ht_pos htm1
      linarith
    nlinarith

-- Sanity checks

/-- In the path $0 - 1 - 2$, both edges have $N(e) = \{0, 1, 2\}$. -/
@[category test, AMS 5]
example : maxEdgeNeighborhood
    (SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 3)) = 3 := by
  decide

/-- In the complete graph on four vertices, every edge has $N(e)$ equal to the vertex set. -/
@[category test, AMS 5]
example : maxEdgeNeighborhood (⊤ : SimpleGraph (Fin 4)) = 4 := by
  decide

/-- A graph without edges gives the empty maximum `0`. -/
@[category test, AMS 5]
example : maxEdgeNeighborhood (⊥ : SimpleGraph (Fin 3)) = 0 := by
  decide

/-- In the counterexample on eleven vertices described above, with $a, b, c = 0, 1, 2$,
$x_i = 2 + i$ and $y_i = 6 + i$, the maximum of $|N(e)|$ is $7$. -/
@[category test, AMS 5]
example : maxEdgeNeighborhood
    (SimpleGraph.fromEdgeSet
      {s(0, 1), s(1, 2), s(0, 3), s(0, 4), s(0, 5), s(0, 6), s(2, 7), s(2, 8), s(2, 9), s(2, 10),
        s(3, 7), s(4, 8), s(5, 9), s(6, 10),
        s(3, 4), s(3, 5), s(3, 6), s(4, 5), s(4, 6), s(5, 6)} : SimpleGraph (Fin 11)) = 7 := by
  decide +kernel

end WrittenOnTheWallII.GraphConjecture255
