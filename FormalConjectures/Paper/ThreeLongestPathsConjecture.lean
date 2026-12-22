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
# The Three Longest Paths Conjecture

*References:*
- [Ga68] T. Gallai, Problem 4, in *Theory of Graphs* (Proc. Colloq., Tihany, 1966),
  Academic Press, New York, 1968, p. 362.
- [Wa69] H. Walther, *Über die Nichtexistenz eines Knotenpunktes, durch den alle längsten
  Wege eines Graphen gehen*, Journal of Combinatorial Theory 6 (1969), 1–6.
- [Za76] T. Zamfirescu, *On longest paths and circuits in graphs*, Mathematica Scandinavica
  38 (1976), 211–239.
- [Ax09] M. Axenovich, *When do three longest paths have a common vertex?*, Discrete
  Mathematics, Algorithms and Applications 1 (2009), 115–120.
- [CFGL17] G. Chen, J. Faudree, R. J. Gould, M. S. Jacobson, and L. Lesniak, *Intersecting
  longest paths*, Discussiones Mathematicae Graph Theory 37 (2017), 309–317.

In 1966, Tibor Gallai [Ga68] asked whether all longest paths in a finite connected graph
share a common vertex. Walther [Wa69] disproved this with a 25-vertex counterexample, and
Walther–Voss (1974) and Zamfirescu [Za76] reduced the counterexample to 12 vertices.

While any *two* longest paths in a connected graph always share a common vertex (proved below
as `two_longest_paths_intersect`), Zamfirescu [Za76] asked whether any *three* longest paths
in a connected graph must have a common vertex. This remains a well-known open problem in
graph theory.
-/

@[expose] public section
namespace ThreeLongestPathsConjecture

open SimpleGraph

/-- A walk `p` in a simple graph `G` is a **longest path** if it is a path (no repeated
vertices) and its length is at least the length of every path in `G`. -/
def IsLongestPath {V : Type*} (G : SimpleGraph V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ (u' v' : V) (q : G.Walk u' v'), q.IsPath → q.length ≤ p.length

/--
**The Three Longest Paths Conjecture** [Za76]: In any finite connected simple graph, any
three longest paths share at least one common vertex.
-/
@[category research open, AMS 5]
theorem three_longest_paths_conjecture {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected)
    {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (p₁ : G.Walk u₁ v₁) (hp₁ : IsLongestPath G p₁)
    (p₂ : G.Walk u₂ v₂) (hp₂ : IsLongestPath G p₂)
    (p₃ : G.Walk u₃ v₃) (hp₃ : IsLongestPath G p₃) :
    ∃ w : V, w ∈ p₁.support ∧ w ∈ p₂.support ∧ w ∈ p₃.support := by
  sorry

/-- Any two longest paths in a simple graph have the same length. -/
@[category test, AMS 5]
theorem isLongestPath_length_eq {V : Type*} {G : SimpleGraph V}
    {u₁ v₁ u₂ v₂ : V} {p₁ : G.Walk u₁ v₁} {p₂ : G.Walk u₂ v₂}
    (hp₁ : IsLongestPath G p₁) (hp₂ : IsLongestPath G p₂) :
    p₁.length = p₂.length :=
  le_antisymm (hp₂.2 u₁ v₁ p₁ hp₁.1) (hp₁.2 u₂ v₂ p₂ hp₂.1)

/-- In a connected simple graph, any **two** longest paths share at least one common vertex. -/
@[category test, AMS 5]
theorem two_longest_paths_intersect {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    {u₁ v₁ u₂ v₂ : V}
    (p₁ : G.Walk u₁ v₁) (hp₁ : IsLongestPath G p₁)
    (p₂ : G.Walk u₂ v₂) (hp₂ : IsLongestPath G p₂) :
    ∃ w : V, w ∈ p₁.support ∧ w ∈ p₂.support := by
  classical
  by_contra hnone
  push Not at hnone
  -- Choose a shortest path connecting a vertex of p₁ to a vertex of p₂.
  have hex : ∃ k : ℕ, ∃ (a b : V) (w : G.Walk a b),
      a ∈ p₁.support ∧ b ∈ p₂.support ∧ w.IsPath ∧ w.length = k := by
    obtain ⟨w₀⟩ := hG u₁ u₂
    exact ⟨w₀.toPath.1.length, u₁, u₂, w₀.toPath.1,
      p₁.start_mem_support, p₂.start_mem_support, w₀.toPath.2, rfl⟩
  let k := Nat.find hex
  have hk_min : ∀ m < k, ¬ ∃ (a b : V) (w : G.Walk a b),
      a ∈ p₁.support ∧ b ∈ p₂.support ∧ w.IsPath ∧ w.length = m :=
    fun m hm => Nat.find_min hex hm
  obtain ⟨a, b, w, ha, hb, hw_path, hw_len⟩ := Nat.find_spec hex
  -- w has positive length because p₁ and p₂ are vertex-disjoint.
  have hw_pos : 0 < w.length := by
    by_contra h0
    have hlen0 : w.length = 0 := Nat.eq_zero_of_not_pos h0
    have hab : a = b := Walk.eq_of_length_eq_zero hlen0
    exact hnone a ha (hab ▸ hb)
  -- No vertex of w other than a lies in p₁.support.
  have hw_avoid1 : ∀ x ∈ w.support, x ≠ a → x ∉ p₁.support := by
    intro x hx hxa hx1
    have hdrop_path : (w.dropUntil x hx).IsPath := hw_path.dropUntil hx
    have htake_pos : 0 < (w.takeUntil x hx).length := by
      by_contra h0
      exact hxa (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)).symm
    have hsum : (w.takeUntil x hx).length + (w.dropUntil x hx).length = w.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hlt : (w.dropUntil x hx).length < k := by omega
    exact hk_min _ hlt ⟨x, b, w.dropUntil x hx, hx1, hb, hdrop_path, rfl⟩
  -- No vertex of w other than b lies in p₂.support.
  have hw_avoid2 : ∀ x ∈ w.support, x ≠ b → x ∉ p₂.support := by
    intro x hx hxb hx2
    have htake_path : (w.takeUntil x hx).IsPath := hw_path.takeUntil hx
    have hdrop_pos : 0 < (w.dropUntil x hx).length := by
      by_contra h0
      exact hxb (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0))
    have hsum : (w.takeUntil x hx).length + (w.dropUntil x hx).length = w.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hlt : (w.takeUntil x hx).length < k := by omega
    exact hk_min _ hlt ⟨a, x, w.takeUntil x hx, ha, hx2, htake_path, rfl⟩
  -- Pick the longer half of p₁ ending at a.
  have h1_split : ∃ (x₁ : V) (q₁ : G.Walk x₁ a),
      q₁.IsPath ∧ (∀ z ∈ q₁.support, z ∈ p₁.support) ∧ p₁.length ≤ 2 * q₁.length := by
    have hsum : (p₁.takeUntil a ha).length + (p₁.dropUntil a ha).length = p₁.length := by
      rw [← Walk.length_append, Walk.take_spec]
    by_cases hle : (p₁.dropUntil a ha).length ≤ (p₁.takeUntil a ha).length
    · refine ⟨u₁, p₁.takeUntil a ha, hp₁.1.takeUntil ha, ?_, by omega⟩
      intro z hz
      exact Walk.support_takeUntil_subset_support p₁ ha hz
    · refine ⟨v₁, (p₁.dropUntil a ha).reverse, (hp₁.1.dropUntil ha).reverse, ?_, ?_⟩
      · intro z hz
        rw [Walk.support_reverse, List.mem_reverse] at hz
        exact Walk.support_dropUntil_subset_support p₁ ha hz
      · rw [Walk.length_reverse]; omega
  -- Pick the longer half of p₂ starting at b.
  have h2_split : ∃ (y₂ : V) (q₂ : G.Walk b y₂),
      q₂.IsPath ∧ (∀ z ∈ q₂.support, z ∈ p₂.support) ∧ p₂.length ≤ 2 * q₂.length := by
    have hsum : (p₂.takeUntil b hb).length + (p₂.dropUntil b hb).length = p₂.length := by
      rw [← Walk.length_append, Walk.take_spec]
    by_cases hle : (p₂.dropUntil b hb).length ≤ (p₂.takeUntil b hb).length
    · refine ⟨u₂, (p₂.takeUntil b hb).reverse, (hp₂.1.takeUntil hb).reverse, ?_, ?_⟩
      · intro z hz
        rw [Walk.support_reverse, List.mem_reverse] at hz
        exact Walk.support_takeUntil_subset_support p₂ hb hz
      · rw [Walk.length_reverse]; omega
    · refine ⟨v₂, p₂.dropUntil b hb, hp₂.1.dropUntil hb, ?_, by omega⟩
      intro z hz
      exact Walk.support_dropUntil_subset_support p₂ hb hz
  obtain ⟨x₁, q₁, hq₁_path, hq₁_sub, hq₁_len⟩ := h1_split
  obtain ⟨y₂, q₂, hq₂_path, hq₂_sub, hq₂_len⟩ := h2_split
  -- Helper: in any path, no element of support.tail equals the start vertex.
  have ne_start_of_mem_tail : ∀ {s t : V} (r : G.Walk s t), r.IsPath →
      ∀ z ∈ r.support.tail, z ≠ s := by
    intro s t r hr z hz hzs
    subst hzs
    cases r with
    | nil => simp at hz
    | cons _ rest =>
      have hnodup := hr.support_nodup
      simp only [Walk.support_cons, List.tail_cons] at hnodup hz
      exact (List.nodup_cons.mp hnodup).1 hz
  -- Concatenate q₁, w, and q₂ to obtain a strictly longer path.
  let q : G.Walk x₁ y₂ := (q₁.append w).append q₂
  have hq₁w_path : (q₁.append w).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hq₁_path.support_nodup, hw_path.support_nodup.tail, ?_⟩
    intro z hz1 z' hzw hzz
    subst hzz
    exact hw_avoid1 z (List.mem_of_mem_tail hzw) (ne_start_of_mem_tail w hw_path z hzw)
      (hq₁_sub z hz1)
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hq₁w_path.support_nodup, hq₂_path.support_nodup.tail, ?_⟩
    intro z hz1 z' hz2 hzz
    subst hzz
    have hz_p2 : z ∈ p₂.support := hq₂_sub z (List.mem_of_mem_tail hz2)
    have hzb : z ≠ b := ne_start_of_mem_tail q₂ hq₂_path z hz2
    rw [Walk.support_append, List.mem_append] at hz1
    rcases hz1 with hzq1 | hzw
    · exact hnone z (hq₁_sub z hzq1) hz_p2
    · exact hw_avoid2 z (List.mem_of_mem_tail hzw) hzb hz_p2
  have hlen_eq : p₁.length = p₂.length := isLongestPath_length_eq hp₁ hp₂
  have hq_len : p₁.length < q.length := by
    have : q.length = q₁.length + w.length + q₂.length := by
      simp [q, Walk.length_append]
    omega
  exact absurd (hp₁.2 x₁ y₂ q hq_path) (not_le.mpr hq_len)

/-- Every longest path in a complete graph visits all vertices, so the conjecture holds for
complete graphs. -/
@[category test, AMS 5]
theorem three_longest_paths_complete {V : Type*} [Nonempty V]
    {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (p₁ : (⊤ : SimpleGraph V).Walk u₁ v₁) (hp₁ : IsLongestPath (⊤ : SimpleGraph V) p₁)
    (p₂ : (⊤ : SimpleGraph V).Walk u₂ v₂) (hp₂ : IsLongestPath (⊤ : SimpleGraph V) p₂)
    (p₃ : (⊤ : SimpleGraph V).Walk u₃ v₃) (hp₃ : IsLongestPath (⊤ : SimpleGraph V) p₃) :
    ∃ w : V, w ∈ p₁.support ∧ w ∈ p₂.support ∧ w ∈ p₃.support := by
  have hmem : ∀ {u v : V} (p : (⊤ : SimpleGraph V).Walk u v),
      IsLongestPath (⊤ : SimpleGraph V) p → ∀ w : V, w ∈ p.support := by
    intro u v p hp w
    by_contra hw
    have hvw : (⊤ : SimpleGraph V).Adj v w := by
      simp only [top_adj]
      intro h
      exact hw (h ▸ p.end_mem_support)
    have hpath : (p.concat hvw).IsPath := by
      rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
      refine ⟨hp.1.support_nodup, List.nodup_singleton w, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton.mp hy] at hxy
      exact hw (hxy ▸ hx)
    have hle := hp.2 u w (p.concat hvw) hpath
    rw [Walk.length_concat] at hle
    omega
  obtain ⟨w⟩ := ‹Nonempty V›
  exact ⟨w, hmem p₁ hp₁ w, hmem p₂ hp₂ w, hmem p₃ hp₃ w⟩

/-- In a star graph on `Option (Fin n)` (center `none`, leaves `some i`) with `n ≥ 1`,
every longest path passes through the center, so any three longest paths share `none`. -/
@[category test, AMS 5]
theorem three_longest_paths_star (n : ℕ) (hn : 0 < n) :
    let G : SimpleGraph (Option (Fin n)) := SimpleGraph.fromRel (fun a b => a = none ∧ b ≠ none)
    ∀ {u₁ v₁ u₂ v₂ u₃ v₃ : Option (Fin n)}
      (p₁ : G.Walk u₁ v₁) (_ : IsLongestPath G p₁)
      (p₂ : G.Walk u₂ v₂) (_ : IsLongestPath G p₂)
      (p₃ : G.Walk u₃ v₃) (_ : IsLongestPath G p₃),
      ∃ w : Option (Fin n), w ∈ p₁.support ∧ w ∈ p₂.support ∧ w ∈ p₃.support := by
  intro G u₁ v₁ u₂ v₂ u₃ v₃ p₁ hp₁ p₂ hp₂ p₃ hp₃
  have hadj0 : G.Adj none (some ⟨0, hn⟩) := by
    simp [G, SimpleGraph.fromRel_adj]
  have hcenter : ∀ {u v : Option (Fin n)} (p : G.Walk u v),
      IsLongestPath G p → none ∈ p.support := by
    intro u v p hp
    have hlen : 1 ≤ p.length := by
      have h1 := hp.2 none (some ⟨0, hn⟩) (Walk.cons hadj0 Walk.nil) (by simp)
      simpa using h1
    cases p with
    | nil => simp at hlen
    | @cons _ b _ hab rest =>
      have : u = none ∨ b = none := by
        simp only [G, SimpleGraph.fromRel_adj] at hab
        rcases hab.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases this with rfl | rfl
      · exact Walk.start_mem_support _
      · exact List.mem_cons_of_mem u (Walk.start_mem_support rest)
  exact ⟨none, hcenter p₁ hp₁, hcenter p₂ hp₂, hcenter p₃ hp₃⟩

end ThreeLongestPathsConjecture
