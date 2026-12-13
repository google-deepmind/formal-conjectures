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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Real.Basic
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

/-- The average eccentricity of a graph `G`: the mean of `G.eccent v` over all vertices,
converted to a real number. Returns 0 if the graph has no vertices. -/
noncomputable def averageEccentricity (G : SimpleGraph α) : ℝ :=
  (∑ v : α, (G.eccent v).toNat) / (Fintype.card α : ℝ)

/-- The diameter of a finite graph as a computable natural number: the maximum BFS distance
(`computable_dist`) over all ordered pairs of vertices. -/
def computable_ediam (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup fun p : α × α => computable_dist G p.1 p.2

/-- For a connected finite graph, the extended diameter `ediam` equals the computable diameter. -/
theorem ediam_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α]
    (hc : G.Connected) : G.ediam = (computable_ediam G : ℕ∞) := by
  apply le_antisymm
  · rw [ediam_le_iff]; intro u v
    rw [← (hc.preconnected u v).coe_dist_eq_edist, dist_eq_computable]
    exact_mod_cast Finset.le_sup (f := fun p : α × α => computable_dist G p.1 p.2) (Finset.mem_univ (u, v))
  · obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (α × α)) Finset.univ_nonempty
      (fun p : α × α => computable_dist G p.1 p.2)
    have hp' : computable_ediam G = computable_dist G p.1 p.2 := hp
    rw [hp', ← dist_eq_computable, (hc.preconnected p.1 p.2).coe_dist_eq_edist]
    exact edist_le_ediam

/-- The eccentricity of a vertex `u` in a finite graph as a computable natural number:
the maximum BFS distance (`computable_dist`) from `u` to any vertex. -/
def computable_eccent (G : SimpleGraph α) [DecidableRel G.Adj] (u : α) : ℕ :=
  Finset.univ.sup fun v => computable_dist G u v

/-- The radius of a finite graph as a computable natural number: the minimum, over all vertices,
of the computable eccentricity. -/
def computable_radius (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α] : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (computable_eccent G)

/-- For a connected finite graph, the eccentricity `eccent u` equals the computable eccentricity. -/
theorem eccent_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α]
    (hc : G.Connected) (u : α) : G.eccent u = (computable_eccent G u : ℕ∞) := by
  apply le_antisymm
  · rw [eccent_le_iff]; intro v
    rw [← (hc.preconnected u v).coe_dist_eq_edist, dist_eq_computable]
    exact_mod_cast Finset.le_sup (f := fun v => computable_dist G u v) (Finset.mem_univ v)
  · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset α) Finset.univ_nonempty
      (fun v => computable_dist G u v)
    have hv' : computable_eccent G u = computable_dist G u v := hv
    rw [hv', ← dist_eq_computable, (hc.preconnected u v).coe_dist_eq_edist]
    exact edist_le_eccent

/-- For a connected finite graph, the radius `radius` equals the computable radius. -/
theorem radius_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α]
    (hc : G.Connected) : G.radius = (computable_radius G : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨u0, -, hu0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty) (computable_eccent G)
    have h0 : computable_radius G = computable_eccent G u0 := hu0
    rw [h0, ← eccent_eq_computable G hc u0]
    exact radius_le_eccent
  · obtain ⟨u1, hu1⟩ := G.exists_eccent_eq_radius
    rw [← hu1, eccent_eq_computable G hc u1]
    exact_mod_cast Finset.inf'_le (computable_eccent G) (Finset.mem_univ u1)

/-! ### Centers and leaf-distance sums in trees -/

omit [Fintype α] [DecidableEq α] in
private lemma IsTree.isPath_append_of_dist_add {T : SimpleGraph α} (hT : T.IsTree)
    {u v w : α} {p : T.Walk u v} {q : T.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hadd : T.dist u v + T.dist v w = T.dist u w) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun z hzp z' hzq hzz' => ?_⟩
  subst hzz'
  have hzq' : z ∈ q.support := List.mem_of_mem_tail hzq
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
  obtain ⟨j, hj_eq, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hzq'
  have h1 : T.dist u (p.getVert i) = i := by
    simpa [Walk.getVert_zero] using hT.dist_getVert_eq_sub hp (Nat.zero_le i) hi
  have h2 : T.dist (p.getVert i) v = p.length - i := by
    simpa [Walk.getVert_length] using hT.dist_getVert_eq_sub hp hi le_rfl
  have h3 : T.dist v (q.getVert j) = j := by
    simpa [Walk.getVert_zero] using hT.dist_getVert_eq_sub hq (Nat.zero_le j) hj
  have h4 : T.dist (q.getVert j) w = q.length - j := by
    simpa [Walk.getVert_length] using hT.dist_getVert_eq_sub hq hj le_rfl
  have hplen : T.dist u v = p.length := hT.dist_eq_length_of_isPath hp
  have hqlen : T.dist v w = q.length := hT.dist_eq_length_of_isPath hq
  have htri : T.dist u w ≤ T.dist u (p.getVert i) + T.dist (p.getVert i) w :=
    hT.connected.dist_triangle
  rw [hj_eq] at h3 h4
  have hj0 : j = 0 := by omega
  have hz_eq : p.getVert i = v := by rw [← hj_eq, hj0, Walk.getVert_zero]
  have hnodup := hq.support_nodup
  rw [← Walk.cons_tail_support q, List.nodup_cons] at hnodup
  rw [hz_eq] at hzq
  exact hnodup.1 hzq

omit [Fintype α] [DecidableEq α] in
private lemma IsTree.getVert_eq_of_dist_add {T : SimpleGraph α} (hT : T.IsTree)
    {r u w : α} {p : T.Walk r w} (hp : p.IsPath)
    (hadd : T.dist r u + T.dist u w = T.dist r w) :
    p.getVert (T.dist r u) = u := by
  obtain ⟨p₁, hp₁, hp₁len⟩ := hT.connected.exists_path_of_dist r u
  obtain ⟨p₂, hp₂, _⟩ := hT.connected.exists_path_of_dist u w
  have happ : (p₁.append p₂).IsPath := hT.isPath_append_of_dist_add hp₁ hp₂ hadd
  have heq : p = p₁.append p₂ := (hT.existsUnique_path r w).unique hp happ
  rw [heq, ← hp₁len, Walk.getVert_append]
  simp

/-- Jordan's tree center theorem: the center of a finite tree `T` is either a single vertex
(when `T.diam` is even) or a pair of adjacent vertices (when `T.diam` is odd), and every center
vertex has eccentricity `⌈T.diam / 2⌉ = (T.diam + 1) / 2`. -/
theorem IsTree.exists_center_characterization {T : SimpleGraph α} (hT : T.IsTree) [Nonempty α] :
    (Even T.diam ∧ ∃ c : α, T.center = {c} ∧ ∀ v, T.dist c v ≤ T.diam / 2) ∨
    (Odd T.diam ∧ ∃ c₁ c₂ : α, T.Adj c₁ c₂ ∧ T.center = {c₁, c₂} ∧
      ∀ v, T.dist c₁ v ≤ (T.diam + 1) / 2 ∧ T.dist c₂ v ≤ (T.diam + 1) / 2) := by
  classical
  have hediam : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist x y
  have hpD : p.length = T.diam := hplen.trans hxy
  have hproj : ∀ v : α, ∃ k ≤ T.diam,
      T.dist v x = T.dist v (p.getVert k) + k ∧
      T.dist v y = T.dist v (p.getVert k) + (T.diam - k) := by
    intro v
    obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image (Finset.range (T.diam + 1))
      (fun i => T.dist v (p.getVert i)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    have hk_le : k ≤ T.diam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    have hw : p.getVert k ∈ p.support := p.getVert_mem_support k
    refine ⟨k, hk_le, ?_, ?_⟩
    · obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist v (p.getVert k)
      let r₁ : T.Walk (p.getVert k) x := (p.takeUntil (p.getVert k) hw).reverse
      have hr₁ : r₁.IsPath := (hp.takeUntil hw).reverse
      have hr₁_supp : ∀ z ∈ r₁.support, z ∈ p.support := fun z hz =>
        p.support_takeUntil_subset_support hw (by simpa [r₁] using hz)
      have happ : (q.append r₁).IsPath := by
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨hq.support_nodup, hr₁.support_nodup.tail, fun z hzq z' hzr hzz' => ?_⟩
        subst hzz'
        obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp
          (hr₁_supp z (List.mem_of_mem_tail hzr))
        have hmin : T.dist v (p.getVert k) ≤ T.dist v (p.getVert j) :=
          hk_min j (Finset.mem_range.mpr (by omega))
        obtain ⟨m, hm_eq, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hzq
        have hdm : T.dist v (q.getVert m) = m := by
          simpa [Walk.getVert_zero] using hT.dist_getVert_eq_sub hq (Nat.zero_le m) hm
        rw [hm_eq] at hdm
        have hm_end : m = q.length := by omega
        have hz_eq : p.getVert j = p.getVert k := by rw [← hm_eq, hm_end, Walk.getVert_length]
        have hnd := hr₁.support_nodup
        rw [← Walk.cons_tail_support r₁, List.nodup_cons] at hnd
        rw [hz_eq] at hzr
        exact hnd.1 hzr
      have hlen := hT.dist_eq_length_of_isPath happ
      rw [Walk.length_append, hqlen] at hlen
      have hr₁len : r₁.length = k := by
        rw [← hT.dist_eq_length_of_isPath hr₁, dist_comm]
        simpa [Walk.getVert_zero] using hT.dist_getVert_eq_sub hp (Nat.zero_le k) (by omega)
      omega
    · obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist v (p.getVert k)
      let r₂ : T.Walk (p.getVert k) y := p.dropUntil (p.getVert k) hw
      have hr₂ : r₂.IsPath := hp.dropUntil hw
      have hr₂_supp : ∀ z ∈ r₂.support, z ∈ p.support := fun z hz =>
        p.support_dropUntil_subset_support hw hz
      have happ : (q.append r₂).IsPath := by
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨hq.support_nodup, hr₂.support_nodup.tail, fun z hzq z' hzr hzz' => ?_⟩
        subst hzz'
        obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp
          (hr₂_supp z (List.mem_of_mem_tail hzr))
        have hmin : T.dist v (p.getVert k) ≤ T.dist v (p.getVert j) :=
          hk_min j (Finset.mem_range.mpr (by omega))
        obtain ⟨m, hm_eq, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hzq
        have hdm : T.dist v (q.getVert m) = m := by
          simpa [Walk.getVert_zero] using hT.dist_getVert_eq_sub hq (Nat.zero_le m) hm
        rw [hm_eq] at hdm
        have hm_end : m = q.length := by omega
        have hz_eq : p.getVert j = p.getVert k := by rw [← hm_eq, hm_end, Walk.getVert_length]
        have hnd := hr₂.support_nodup
        rw [← Walk.cons_tail_support r₂, List.nodup_cons] at hnd
        rw [hz_eq] at hzr
        exact hnd.1 hzr
      have hlen := hT.dist_eq_length_of_isPath happ
      rw [Walk.length_append, hqlen] at hlen
      have hr₂len : r₂.length = T.diam - k := by
        rw [← hT.dist_eq_length_of_isPath hr₂]
        have := hT.dist_getVert_eq_sub hp (show k ≤ p.length by omega) le_rfl
        rw [Walk.getVert_length] at this
        rwa [hpD] at this
      omega
  have hdist_mid : ∀ m ≤ T.diam, (m = T.diam / 2 ∨ m = (T.diam + 1) / 2) →
      ∀ v, T.dist (p.getVert m) v ≤ (T.diam + 1) / 2 := by
    intro m hm hmc v
    obtain ⟨k, hk, hkx, hky⟩ := hproj v
    have hdx : T.dist v x ≤ T.diam := T.dist_le_diam hediam
    have hdy : T.dist v y ≤ T.diam := T.dist_le_diam hediam
    have hmw : T.dist (p.getVert m) (p.getVert k) = if m ≤ k then k - m else m - k := by
      split_ifs with hmk
      · exact hT.dist_getVert_eq_sub hp hmk (by omega)
      · rw [dist_comm]; exact hT.dist_getVert_eq_sub hp (by omega) (by omega)
    have htri : T.dist (p.getVert m) v ≤
        T.dist (p.getVert m) (p.getVert k) + T.dist (p.getVert k) v := hT.connected.dist_triangle
    rw [dist_comm (u := p.getVert k)] at htri
    split_ifs at hmw <;> omega
  have hecc_ge : ∀ v : α, (((T.diam + 1) / 2 : ℕ) : ℕ∞) ≤ T.eccent v := by
    intro v
    obtain ⟨k, hk, hkx, hky⟩ := hproj v
    have h1 : (T.dist v x : ℕ∞) ≤ T.eccent v := by
      rw [(hT.connected v x).coe_dist_eq_edist]; exact T.edist_le_eccent
    have h2 : (T.dist v y : ℕ∞) ≤ T.eccent v := by
      rw [(hT.connected v y).coe_dist_eq_edist]; exact T.edist_le_eccent
    by_cases hle : (T.diam + 1) / 2 ≤ T.dist v x
    · exact le_trans (by exact_mod_cast hle) h1
    · exact le_trans (by exact_mod_cast (show (T.diam + 1) / 2 ≤ T.dist v y by omega)) h2
  have hecc_mid : ∀ m ≤ T.diam, (m = T.diam / 2 ∨ m = (T.diam + 1) / 2) →
      T.eccent (p.getVert m) = (((T.diam + 1) / 2 : ℕ) : ℕ∞) := by
    intro m hm hmc
    apply le_antisymm _ (hecc_ge _)
    rw [eccent_le_iff]
    intro v
    rw [← (hT.connected (p.getVert m) v).coe_dist_eq_edist]
    exact_mod_cast hdist_mid m hm hmc v
  have hrad : T.radius = (((T.diam + 1) / 2 : ℕ) : ℕ∞) := by
    apply le_antisymm
    · rw [← hecc_mid (T.diam / 2) (Nat.div_le_self _ _) (Or.inl rfl)]
      exact T.radius_le_eccent
    · obtain ⟨u, hu⟩ := T.exists_eccent_eq_radius
      exact hu ▸ hecc_ge u
  rcases Nat.even_or_odd T.diam with heven | hodd
  · left
    refine ⟨heven, p.getVert (T.diam / 2), ?_, ?_⟩
    · ext v
      simp only [mem_center_iff, Set.mem_singleton_iff, hrad]
      constructor
      · intro hv
        obtain ⟨k, hk, hkx, hky⟩ := hproj v
        have h1 : T.dist v x ≤ (T.diam + 1) / 2 := by
          have : (T.dist v x : ℕ∞) ≤ (((T.diam + 1) / 2 : ℕ) : ℕ∞) := by
            rw [← hv, (hT.connected v x).coe_dist_eq_edist]; exact T.edist_le_eccent
          exact_mod_cast this
        have h2 : T.dist v y ≤ (T.diam + 1) / 2 := by
          have : (T.dist v y : ℕ∞) ≤ (((T.diam + 1) / 2 : ℕ) : ℕ∞) := by
            rw [← hv, (hT.connected v y).coe_dist_eq_edist]; exact T.edist_le_eccent
          exact_mod_cast this
        obtain ⟨r, hr⟩ := heven
        have hk_eq : k = T.diam / 2 := by omega
        have hd0 : T.dist v (p.getVert k) = 0 := by omega
        rw [← hk_eq]; exact hT.connected.dist_eq_zero_iff.mp hd0
      · rintro rfl; exact hecc_mid (T.diam / 2) (Nat.div_le_self _ _) (Or.inl rfl)
    · intro v
      obtain ⟨r, hr⟩ := heven
      have := hdist_mid (T.diam / 2) (Nat.div_le_self _ _) (Or.inl rfl) v
      omega
  · right
    obtain ⟨r, hr⟩ := hodd
    have hm1 : T.diam / 2 = r := by omega
    have hm2 : (T.diam + 1) / 2 = r + 1 := by omega
    refine ⟨⟨r, hr⟩, p.getVert r, p.getVert (r + 1), p.adj_getVert_succ (by omega), ?_, ?_⟩
    · ext v
      simp only [mem_center_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hrad]
      constructor
      · intro hv
        obtain ⟨k, hk, hkx, hky⟩ := hproj v
        have h1 : T.dist v x ≤ r + 1 := by
          have : (T.dist v x : ℕ∞) ≤ (((T.diam + 1) / 2 : ℕ) : ℕ∞) := by
            rw [← hv, (hT.connected v x).coe_dist_eq_edist]; exact T.edist_le_eccent
          have : T.dist v x ≤ (T.diam + 1) / 2 := by exact_mod_cast this
          omega
        have h2 : T.dist v y ≤ r + 1 := by
          have : (T.dist v y : ℕ∞) ≤ (((T.diam + 1) / 2 : ℕ) : ℕ∞) := by
            rw [← hv, (hT.connected v y).coe_dist_eq_edist]; exact T.edist_le_eccent
          have : T.dist v y ≤ (T.diam + 1) / 2 := by exact_mod_cast this
          omega
        have hd0 : T.dist v (p.getVert k) = 0 := by omega
        have hveq : v = p.getVert k := hT.connected.dist_eq_zero_iff.mp hd0
        have hk_cases : k = r ∨ k = r + 1 := by omega
        rcases hk_cases with rfl | rfl <;> simp [hveq]
      · rintro (rfl | rfl)
        · exact hecc_mid r (by omega) (Or.inl hm1.symm)
        · exact hecc_mid (r + 1) (by omega) (Or.inr hm2.symm)
    · intro v
      exact ⟨hdist_mid r (by omega) (Or.inl hm1.symm) v,
        hdist_mid (r + 1) (by omega) (Or.inr hm2.symm) v⟩

/-- In a finite tree `T`, for any rooted subset `S` containing `r` with height bound `H`,
closed under taking neighbours away from `r`, and with a child of `r` in `S` whenever
`T.degree r ≠ 1`, the distances from internal vertices `P = S.filter (T.degree · ≠ 1)` to the
leaf set `L = {v | T.degree v = 1}` satisfy `2 * ∑ v ∈ P, distToSet T v L ≤ (H + 1) * P.card`. -/
theorem IsTree.two_mul_sum_distToSet_leaves_le {T : SimpleGraph α} [DecidableRel T.Adj]
    (hT : T.IsTree) (r : α) (H : ℕ) (S : Finset α)
    (hH : ∀ v ∈ S, T.dist r v ≤ H)
    (hclosed : ∀ u ∈ S, u ≠ r → ∀ w, T.Adj u w → w ∈ S)
    (hr_child : T.degree r ≠ 1 → ∃ w ∈ S, T.Adj r w) :
    let L : Set α := {v | T.degree v = 1}
    let P := S.filter fun v => T.degree v ≠ 1
    2 * ∑ v ∈ P, distToSet T v L ≤ (H + 1) * P.card := by
  classical
  intro L P
  let anc : α → α → Prop := fun u w => T.dist r u + T.dist u w = T.dist r w
  have h_desc_leaf : ∀ v ∈ P, ∃ l ∈ S, T.degree l = 1 ∧ anc v l := by
    intro v hvP
    obtain ⟨hvS, hv_deg⟩ := Finset.mem_filter.mp hvP
    let A := S.filter (anc v)
    have hvA : v ∈ A := Finset.mem_filter.mpr ⟨hvS, by simp [anc]⟩
    obtain ⟨l, hlA, hl_max⟩ := Finset.exists_max_image A (T.dist r) ⟨v, hvA⟩
    obtain ⟨hlS, hl_anc⟩ := Finset.mem_filter.mp hlA
    have hl_ne : l ≠ r := by
      intro hlr
      by_cases hvr : v = r
      · rw [hvr] at hv_deg
        obtain ⟨w, hwS, hrw⟩ := hr_child hv_deg
        have hwA : w ∈ A := Finset.mem_filter.mpr ⟨hwS, by simp [anc, hvr]⟩
        have hle := hl_max w hwA
        have h1 : T.dist r w = 1 := T.dist_eq_one_iff_adj.mpr hrw
        rw [hlr, dist_self] at hle; omega
      · have hpos : 0 < T.dist r v := hT.connected.pos_dist_of_ne (Ne.symm hvr)
        dsimp only [anc] at hl_anc
        rw [hlr, dist_self] at hl_anc; omega
    refine ⟨l, hlS, ?_, hl_anc⟩
    obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist r l
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hl_ne)
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨p.penultimate, (p.adj_penultimate hnil).symm, fun w hadj => ?_⟩
    rcases hT.dist_eq_dist_add_one_of_adj r hadj with hup | hdown
    · obtain ⟨p', hp', hp'len⟩ := hT.connected.exists_path_of_dist r w
      have hl_notMem : l ∉ p'.support := fun hl_mem => by
        obtain ⟨i, hi_eq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hl_mem
        have : T.dist r (p'.getVert i) = i := by
          simpa [Walk.getVert_zero] using hT.dist_getVert_eq_sub hp' (Nat.zero_le i) hi
        rw [hi_eq] at this; omega
      have hcat : (p'.concat hadj.symm).IsPath := hp'.concat hl_notMem hadj.symm
      have heq : p = p'.concat hadj.symm := (hT.existsUnique_path r l).unique hp hcat
      have hw_supp : w ∈ p.support := by
        rw [heq]; exact Walk.support_subset_support_concat _ _ p'.end_mem_support
      exact hT.isAcyclic.eq_penultimate_of_adj_end hp hadj hw_supp
    · exfalso
      have hwS : w ∈ S := hclosed l hlS hl_ne w hadj
      have htri1 : T.dist r w ≤ T.dist r v + T.dist v w := hT.connected.dist_triangle
      have htri2 : T.dist v w ≤ T.dist v l + T.dist l w := hT.connected.dist_triangle
      have hdlw : T.dist l w = 1 := T.dist_eq_one_iff_adj.mpr hadj
      have hw_anc : anc v w := by dsimp only [anc] at hl_anc ⊢; omega
      have hle := hl_max w (Finset.mem_filter.mpr ⟨hwS, hw_anc⟩)
      omega
  have hdist_le_leaf : ∀ v l, T.degree l = 1 → distToSet T v L ≤ T.dist v l := fun v l hl_deg => by
    unfold distToSet
    split_ifs with hne
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨l, by simpa [L] using hl_deg, rfl⟩)
    · exact absurd ⟨l, by simpa [L] using hl_deg⟩ hne
  have h_sum_bound : ∀ v ∈ P, distToSet T v L + T.dist r v ≤ H := by
    intro v hvP
    obtain ⟨l, hlS, hl_deg, hl_anc⟩ := h_desc_leaf v hvP
    have hdist_le : distToSet T v L ≤ T.dist v l := hdist_le_leaf v l hl_deg
    have hrl : T.dist r l ≤ H := hH l hlS
    dsimp only [anc] at hl_anc; omega
  have h_desc_card : ∀ v ∈ P, distToSet T v L ≤ (P.filter (anc v)).card := by
    intro v hvP
    obtain ⟨hvS, hv_deg⟩ := Finset.mem_filter.mp hvP
    obtain ⟨l, hlS, hl_deg, hl_anc⟩ := h_desc_leaf v hvP
    have hdist_le : distToSet T v L ≤ T.dist v l := hdist_le_leaf v l hl_deg
    obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist v l
    have hmem_S : ∀ j ≤ q.length, q.getVert (q.length - j) ∈ S := by
      intro j
      induction j with
      | zero => intro _; simp [Walk.getVert_length, hlS]
      | succ j ih =>
        intro hj
        by_cases h0 : q.length - (j + 1) = 0
        · rw [h0, Walk.getVert_zero]; exact hvS
        · have huS : q.getVert (q.length - j) ∈ S := ih (by omega)
          have hdu : T.dist v (q.getVert (q.length - j)) = q.length - j := by
            simpa [Walk.getVert_zero] using
              hT.dist_getVert_eq_sub hq (Nat.zero_le _) (by omega)
          have hu_ne : q.getVert (q.length - j) ≠ r := by
            intro heq
            have h1 : T.dist r (q.getVert (q.length - j)) = 0 := by simp [heq]
            have h2 : T.dist (q.getVert (q.length - j)) l = j := by
              have := hT.dist_getVert_eq_sub hq (show q.length - j ≤ q.length by omega) le_rfl
              simpa [Walk.getVert_length, show q.length - (q.length - j) = j by omega] using this
            have htri : T.dist r l ≤ T.dist r (q.getVert (q.length - j)) +
                T.dist (q.getVert (q.length - j)) l := hT.connected.dist_triangle
            dsimp only [anc] at hl_anc; omega
          have hadj : T.Adj (q.getVert (q.length - j)) (q.getVert (q.length - (j + 1))) := by
            have := q.adj_getVert_succ (show q.length - (j + 1) < q.length by omega)
            rw [show q.length - (j + 1) + 1 = q.length - j by omega] at this
            exact this.symm
          exact hclosed _ huS hu_ne _ hadj
    have hcard_le : (Finset.range q.length).card ≤ (P.filter (anc v)).card := by
      refine Finset.card_le_card_of_injOn q.getVert (fun i hi => ?_) ?_
      · have hi_lt : i < q.length := Finset.mem_range.mp hi
        have hwS : q.getVert i ∈ S := by
          have := hmem_S (q.length - i) (by omega)
          rwa [show q.length - (q.length - i) = i by omega] at this
        have hdv : T.dist v (q.getVert i) = i := by
          simpa [Walk.getVert_zero] using hT.dist_getVert_eq_sub hq (Nat.zero_le i) (by omega)
        have hdl : T.dist (q.getVert i) l = q.length - i := by
          simpa [Walk.getVert_length] using hT.dist_getVert_eq_sub hq (by omega) le_rfl
        have hanc_w : anc v (q.getVert i) := by
          have h1 : T.dist r (q.getVert i) ≤ T.dist r v + T.dist v (q.getVert i) :=
            hT.connected.dist_triangle
          have h2 : T.dist r l ≤ T.dist r (q.getVert i) + T.dist (q.getVert i) l :=
            hT.connected.dist_triangle
          dsimp only [anc] at hl_anc ⊢; omega
        have hdeg_ne : T.degree (q.getVert i) ≠ 1 := by
          by_cases hi0 : i = 0
          · rw [hi0, Walk.getVert_zero]; exact hv_deg
          · have hadj1 : T.Adj (q.getVert i) (q.getVert (i - 1)) := by
              have := q.adj_getVert_succ (show i - 1 < q.length by omega)
              rw [show i - 1 + 1 = i by omega] at this
              exact this.symm
            have hadj2 : T.Adj (q.getVert i) (q.getVert (i + 1)) := q.adj_getVert_succ hi_lt
            have hne : q.getVert (i - 1) ≠ q.getVert (i + 1) := fun heq => by
              have := hq.getVert_injOn (show i - 1 ≤ q.length by omega)
                (show i + 1 ≤ q.length by omega) heq
              omega
            have hsub : ({q.getVert (i - 1), q.getVert (i + 1)} : Finset α) ⊆
                T.neighborFinset (q.getVert i) := by
              simp [Finset.insert_subset_iff, hadj1, hadj2]
            have h2 : 2 ≤ T.degree (q.getVert i) := (Finset.card_pair hne).symm.trans_le <|
              (Finset.card_le_card hsub).trans_eq (T.card_neighborFinset_eq_degree _)
            omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwS, hdeg_ne⟩, hanc_w⟩
      · intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_range] at hi hj
        exact hq.getVert_injOn (show i ∈ {n | n ≤ q.length} by simp; omega)
          (show j ∈ {n | n ≤ q.length} by simp; omega) hij
    rw [Finset.card_range, hqlen] at hcard_le
    exact hdist_le.trans hcard_le
  have h_anc_card : ∀ w ∈ P, (P.filter fun u => anc u w).card ≤ T.dist r w + 1 := by
    intro w _
    obtain ⟨p, hp, _⟩ := hT.connected.exists_path_of_dist r w
    have hcard : (P.filter fun u => anc u w).card ≤ (Finset.range (T.dist r w + 1)).card := by
      refine Finset.card_le_card_of_injOn (T.dist r) (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ heq => ?_)
      · have hanc_u : anc u w := (Finset.mem_filter.mp hu).2
        exact Finset.mem_range.mpr (by dsimp only [anc] at hanc_u; omega)
      · have h1 := hT.getVert_eq_of_dist_add hp (Finset.mem_filter.mp hu₁).2
        have h2 := hT.getVert_eq_of_dist_add hp (Finset.mem_filter.mp hu₂).2
        rw [← h1, ← h2, heq]
    simpa using hcard
  have hswap : ∑ u ∈ P, (P.filter (anc u)).card = ∑ w ∈ P, (P.filter fun u => anc u w).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hsum1 : ∑ v ∈ P, distToSet T v L ≤ ∑ v ∈ P, (T.dist r v + 1) :=
    (Finset.sum_le_sum h_desc_card).trans (hswap ▸ Finset.sum_le_sum h_anc_card)
  have hsum2 : ∑ v ∈ P, (distToSet T v L + (T.dist r v + 1)) ≤ ∑ _v ∈ P, (H + 1) :=
    Finset.sum_le_sum fun v hv => by have := h_sum_bound v hv; omega
  have hsum_add : 2 * ∑ v ∈ P, distToSet T v L ≤
      ∑ v ∈ P, (distToSet T v L + (T.dist r v + 1)) := by
    rw [Finset.sum_add_distrib, two_mul]
    exact Nat.add_le_add_left hsum1 _
  calc 2 * ∑ v ∈ P, distToSet T v L
      ≤ ∑ _v ∈ P, (H + 1) := hsum_add.trans hsum2
    _ = (H + 1) * P.card := by simp [mul_comm]

/-- In a nontrivial finite tree `T`, the center cardinality times the sum of distances from
internal vertices `P = {v | T.degree v ≠ 1}` to leaves `L = {v | T.degree v = 1}` is at most
`((T.diam + 2) / 2) * P.card`. -/
theorem IsTree.center_ncard_mul_sum_distToSet_leaves_le {T : SimpleGraph α} [DecidableRel T.Adj]
    (hT : T.IsTree) [Nontrivial α] :
    let L : Set α := {v | T.degree v = 1}
    let P := Finset.univ.filter fun v => T.degree v ≠ 1
    T.center.ncard * ∑ v ∈ P, distToSet T v L ≤ ((T.diam + 2) / 2) * P.card := by
  classical
  intro L P
  rcases hT.exists_center_characterization with
    ⟨⟨r, hr⟩, c, hcenter, hdist⟩ | ⟨⟨r, hr⟩, c₁, c₂, hadj, hcenter, hdist⟩
  · have hnc : T.center.ncard = 1 := by rw [hcenter, Set.ncard_singleton]
    have hsum := hT.two_mul_sum_distToSet_leaves_le c r Finset.univ
      (fun v _ => by have := hdist v; omega)
      (fun _ _ _ _ _ => Finset.mem_univ _)
      (fun _ => by
        obtain ⟨w, hne⟩ := exists_ne c
        obtain ⟨p⟩ := hT.connected c w
        cases p with
        | nil => exact absurd rfl hne.symm
        | @cons _ z _ hcz _ => exact ⟨z, Finset.mem_univ z, hcz⟩)
    change 2 * ∑ v ∈ P, distToSet T v L ≤ (r + 1) * P.card at hsum
    rw [hnc, one_mul, show (T.diam + 2) / 2 = r + 1 by omega]
    omega
  · have hnc : T.center.ncard = 2 := by rw [hcenter, Set.ncard_pair hadj.ne]
    have hside : ∀ a b : α, T.Adj a b → (∀ v, T.dist b v ≤ r + 1) →
        let S := Finset.univ.filter fun v => T.dist a v < T.dist b v
        2 * ∑ v ∈ S.filter fun v => T.degree v ≠ 1, distToSet T v L ≤
          (r + 1) * (S.filter fun v => T.degree v ≠ 1).card := by
      intro a b hab hdb S
      refine hT.two_mul_sum_distToSet_leaves_le a r S ?_ ?_ ?_
      · intro v hv
        have hlt : T.dist a v < T.dist b v := (Finset.mem_filter.mp hv).2
        have := hdb v; omega
      · intro u hu hua w huw
        have hlt : T.dist a u < T.dist b u := (Finset.mem_filter.mp hu).2
        have hbu : T.dist b u = T.dist a u + 1 := by
          rcases hT.dist_eq_dist_add_one_of_adj u hab with h1 | h1 <;>
            rw [dist_comm (u := u), dist_comm (u := u)] at h1 <;> omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        by_contra hge
        have hbw : T.dist a w = T.dist b w + 1 := by
          rcases hT.dist_eq_dist_add_one_of_adj w hab with h1 | h1 <;>
            rw [dist_comm (u := w), dist_comm (u := w)] at h1 <;> omega
        have hda : T.dist a u = T.dist a w + 1 ∨ T.dist a w = T.dist a u + 1 :=
          hT.dist_eq_dist_add_one_of_adj a huw
        have hdb' : T.dist b u = T.dist b w + 1 ∨ T.dist b w = T.dist b u + 1 :=
          hT.dist_eq_dist_add_one_of_adj b huw
        have hdaw : T.dist a w = T.dist a u + 1 := by omega
        have hdbw : T.dist b u = T.dist b w + 1 := by omega
        obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist a u
        have hb_notMem : b ∉ p.support := fun hbm => by
          obtain ⟨i, hi_eq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hbm
          have h1 : T.dist a (p.getVert i) = i := by
            simpa [Walk.getVert_zero] using hT.dist_getVert_eq_sub hp (Nat.zero_le i) hi
          have h2 : T.dist (p.getVert i) u = p.length - i := by
            simpa [Walk.getVert_length] using hT.dist_getVert_eq_sub hp hi le_rfl
          have h1' : T.dist a b = 1 := T.dist_eq_one_iff_adj.mpr hab
          rw [hi_eq] at h1 h2; omega
        have hq : (Walk.cons hab.symm p).IsPath := hp.cons hb_notMem
        obtain ⟨p', hp', hp'len⟩ := hT.connected.exists_path_of_dist b w
        have hu_notMem : u ∉ p'.support := fun hum => by
          obtain ⟨i, hi_eq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hum
          have h1 : T.dist b (p'.getVert i) = i := by
            simpa [Walk.getVert_zero] using hT.dist_getVert_eq_sub hp' (Nat.zero_le i) hi
          rw [hi_eq] at h1; omega
        have hq' : (p'.concat huw.symm).IsPath := hp'.concat hu_notMem huw.symm
        have heq : Walk.cons hab.symm p = p'.concat huw.symm :=
          (hT.existsUnique_path b u).unique hq hq'
        have hw_mem : w ∈ (Walk.cons hab.symm p).support := by
          rw [heq]; exact Walk.support_subset_support_concat _ _ p'.end_mem_support
        rw [Walk.support_cons, List.mem_cons] at hw_mem
        rcases hw_mem with rfl | hwp
        · simp only [dist_self] at hdbw
          exact hua (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
        · obtain ⟨i, hi_eq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
          have h1 : T.dist a (p.getVert i) = i := by
            simpa [Walk.getVert_zero] using hT.dist_getVert_eq_sub hp (Nat.zero_le i) hi
          rw [hi_eq] at h1; omega
      · intro hdeg
        have hpos : 1 ≤ T.degree a := Finset.card_pos.mpr ⟨b, (T.mem_neighborFinset _ _).mpr hab⟩
        have h2 : 1 < (T.neighborFinset a).card := by
          rw [T.card_neighborFinset_eq_degree a]; omega
        obtain ⟨w, hw, hwb⟩ := Finset.exists_mem_ne h2 b
        have haw : T.Adj a w := (T.mem_neighborFinset _ _).mp hw
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩, haw⟩
        have h1 : T.dist a w = 1 := T.dist_eq_one_iff_adj.mpr haw
        have hne : T.dist b w ≠ 0 := fun h0 => hwb (hT.connected.dist_eq_zero_iff.mp h0).symm
        rcases hT.dist_eq_dist_add_one_of_adj w hab with h | h <;>
          rw [dist_comm (u := w), dist_comm (u := w)] at h <;> omega
    have h1 := hside c₁ c₂ hadj (fun v => by have := (hdist v).2; omega)
    have h2 := hside c₂ c₁ hadj.symm (fun v => by have := (hdist v).1; omega)
    let P₁ := (Finset.univ.filter fun v => T.dist c₁ v < T.dist c₂ v).filter fun v => T.degree v ≠ 1
    let P₂ := (Finset.univ.filter fun v => T.dist c₂ v < T.dist c₁ v).filter fun v => T.degree v ≠ 1
    have hdisj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ => by
      have a := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
      have b := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
      omega
    have hunion : P₁ ∪ P₂ = P := by
      ext v
      simp only [P₁, P₂, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : T.dist c₁ v ≠ T.dist c₂ v := by
        rw [dist_comm (u := c₁), dist_comm (u := c₂)]; exact hT.dist_ne_of_adj v hadj
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨hgt, h⟩
    rw [hnc, show (T.diam + 2) / 2 = r + 1 by omega, ← hunion,
      Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj, mul_add, mul_add]
    exact Nat.add_le_add h1 h2

end SimpleGraph
