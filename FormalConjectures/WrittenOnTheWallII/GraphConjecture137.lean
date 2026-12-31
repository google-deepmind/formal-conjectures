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
# Written on the Wall II - Conjecture 137

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a proof submitted on 24
November 2026 that has not been reviewed.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture137

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 137](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$,
$$\mathrm{path}(G) \ge \frac{4}{p(\overline{G})},$$
where $\mathrm{path}(G)$ is the number of vertices of a largest induced path of $G$ and
$p(\overline{G})$ is the path covering number of the complement of $G$.

The statement assumes $n \ge 2$: for the one-vertex graph both sides are $1$ and $4$.
-/
@[category research open, AMS 5]
theorem conjecture137 [Nontrivial α] (G : SimpleGraph α) (h : G.Connected) :
    (4 : ℝ) / Gᶜ.pathCoverNumber ≤ G.path := by
  let IsConnOn : SimpleGraph α → Finset α → Prop :=
    fun H S => ∀ u ∈ S, ∀ v ∈ S, ∃ p : H.Walk u v, ∀ w ∈ p.support, w ∈ S
  have exists_adj_of_walk : ∀ {H : SimpleGraph α} {u v : α} (p : H.Walk u v) (A : Set α),
      u ∈ A → v ∉ A → ∃ a ∈ p.support, ∃ b ∈ p.support, a ∈ A ∧ b ∉ A ∧ H.Adj a b := by
    intro H u v p A hu hv
    induction p with
    | nil => exact absurd hu hv
    | @cons x y z hadj q ih =>
      by_cases hy : y ∈ A
      · obtain ⟨a, ha, b, hb, haA, hbA, hab⟩ := ih hy hv
        exact ⟨a, List.mem_cons_of_mem x ha, b, List.mem_cons_of_mem x hb, haA, hbA, hab⟩
      · exact ⟨x, List.mem_cons_self, y, List.mem_cons_of_mem x q.start_mem_support, hu, hy, hadj⟩
  have isInducedPath_four_compl : ∀ {H : SimpleGraph α} {a b c d : α},
      H.isInducedPath [a, b, c, d] → Hᶜ.isInducedPath [c, a, d, b] := by
    intro H a b c d hp
    rcases hp with ⟨hnodup, hadj⟩
    have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnodup
      tauto
    have h01 : H.Adj a b := (hadj ⟨0, by simp⟩ ⟨1, by simp⟩).mpr (by simp)
    have h12 : H.Adj b c := (hadj ⟨1, by simp⟩ ⟨2, by simp⟩).mpr (by simp)
    have h23 : H.Adj c d := (hadj ⟨2, by simp⟩ ⟨3, by simp⟩).mpr (by simp)
    have h02 : ¬ H.Adj a c := mt (hadj ⟨0, by simp⟩ ⟨2, by simp⟩).mp (by simp)
    have h03 : ¬ H.Adj a d := mt (hadj ⟨0, by simp⟩ ⟨3, by simp⟩).mp (by simp)
    have h13 : ¬ H.Adj b d := mt (hadj ⟨1, by simp⟩ ⟨3, by simp⟩).mp (by simp)
    have h20 : ¬ H.Adj c a := fun h' => h02 h'.symm
    have h30 : ¬ H.Adj d a := fun h' => h03 h'.symm
    have h31 : ¬ H.Adj d b := fun h' => h13 h'.symm
    refine ⟨?_, ?_⟩
    · simp [hne.1, hne.2.1.symm, hne.2.2.1, hne.2.2.2.1.symm,
        hne.2.2.2.2.1.symm, hne.2.2.2.2.2]
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [SimpleGraph.compl_adj, hne.1, hne.1.symm, hne.2.1, hne.2.1.symm,
          hne.2.2.1, hne.2.2.1.symm, hne.2.2.2.1, hne.2.2.2.1.symm,
          hne.2.2.2.2.1, hne.2.2.2.2.1.symm, hne.2.2.2.2.2, hne.2.2.2.2.2.symm,
          h01, h01.symm, h12, h12.symm, h23, h23.symm, h02, h20, h03, h30, h13, h31]
  have isInducedPath_four_mk : ∀ {H : SimpleGraph α} {a b c d : α},
      H.Adj a b → H.Adj b c → H.Adj c d →
      ¬ H.Adj a c → ¬ H.Adj a d → ¬ H.Adj b d →
      a ≠ c → a ≠ d → b ≠ d → H.isInducedPath [a, b, c, d] := by
    intro H a b c d hab hbc hcd hac had hbd hne_ac hne_ad hne_bd
    have hca : ¬ H.Adj c a := fun h' => hac h'.symm
    have hda : ¬ H.Adj d a := fun h' => had h'.symm
    have hdb : ¬ H.Adj d b := fun h' => hbd h'.symm
    refine ⟨?_, ?_⟩
    · simp [hab.ne, hne_ac, hne_ad, hbc.ne, hne_bd, hcd.ne]
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm, hac, hca, had, hda, hbd, hdb]
  have seinsche_step : ∀ (H : SimpleGraph α),
      (∀ a b c d : α, ¬ H.isInducedPath [a, b, c, d]) →
      ∀ (S : Finset α) (v : α), v ∈ S → 3 ≤ S.card →
      IsConnOn H S → IsConnOn Hᶜ S → ¬ IsConnOn H (S.erase v) → False := by
    intro H hP4 S v hvS hcard hconnH hconnHc hnot
    set S' := S.erase v with hS'_def
    have hS'_nonempty : S'.Nonempty := by
      have : 2 ≤ S'.card := by rw [hS'_def, Finset.card_erase_of_mem hvS]; omega
      exact Finset.card_pos.mp (by omega)
    have hy0_ex : ∃ y₀ ∈ S', ¬ H.Adj v y₀ := by
      obtain ⟨u, hu⟩ := hS'_nonempty
      have huS : u ∈ S := Finset.mem_of_mem_erase hu
      have huv : v ≠ u := (Finset.ne_of_mem_erase hu).symm
      obtain ⟨p, hp⟩ := hconnHc v hvS u huS
      obtain ⟨a, _, b, hb, haA, hbA, hab⟩ :=
        exists_adj_of_walk p {v} (Set.mem_singleton v) (by simp [huv.symm])
      have hav : a = v := haA
      rw [hav] at hab
      have hbv : b ≠ v := hbA
      have hbS' : b ∈ S' := Finset.mem_erase.mpr ⟨hbv, hp b hb⟩
      exact ⟨b, hbS', hab.2⟩
    obtain ⟨y₀, hy₀S', hvy₀⟩ := hy0_ex
    let C : Set α := {w | ∃ p : H.Walk y₀ w, ∀ t ∈ p.support, t ∈ S'}
    have hy₀C : y₀ ∈ C := ⟨Walk.nil, fun t ht => by
      simp only [Walk.support_nil, List.mem_singleton] at ht
      rwa [ht]⟩
    have hC_closed : ∀ a ∈ C, ∀ b ∈ S', H.Adj a b → b ∈ C := by
      rintro a ⟨p, hp⟩ b hbS' hab
      refine ⟨p.concat hab, fun t ht => ?_⟩
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact hp t ht
      · exact hbS'
    have hu_out_ex : ∃ u_out ∈ S', u_out ∉ C := by
      by_contra hall
      push Not at hall
      apply hnot
      intro a ha b hb
      obtain ⟨pa, hpa⟩ := hall a ha
      obtain ⟨pb, hpb⟩ := hall b hb
      refine ⟨pa.reverse.append pb, fun t ht => ?_⟩
      rw [Walk.support_append, List.mem_append] at ht
      rcases ht with ht | ht
      · rw [Walk.support_reverse, List.mem_reverse] at ht
        exact hpa t ht
      · exact hpb t (List.mem_of_mem_tail ht)
    obtain ⟨u_out, hu_outS', hu_outC⟩ := hu_out_ex
    have hw1_ex : ∃ w₁ ∈ S', w₁ ∈ C ∧ H.Adj v w₁ := by
      obtain ⟨p, hp⟩ := hconnH y₀ (Finset.mem_of_mem_erase hy₀S')
        u_out (Finset.mem_of_mem_erase hu_outS')
      obtain ⟨a, ha, b, hb, haC, hbC, hab⟩ := exists_adj_of_walk p C hy₀C hu_outC
      have hbS : b ∈ S := hp b hb
      have hbv : b = v := by
        by_contra hne
        exact hbC (hC_closed a haC b (Finset.mem_erase.mpr ⟨hne, hbS⟩) hab)
      rw [hbv] at hab
      have haS' : a ∈ S' := Finset.mem_erase.mpr ⟨hab.ne, hp a ha⟩
      exact ⟨a, haS', haC, hab.symm⟩
    obtain ⟨w₁, _, hw₁C, hvw₁⟩ := hw1_ex
    have hz_ex : ∃ z ∈ S', z ∉ C ∧ H.Adj v z := by
      obtain ⟨p, hp⟩ := hconnH y₀ (Finset.mem_of_mem_erase hy₀S')
        u_out (Finset.mem_of_mem_erase hu_outS')
      have hu_outCv : u_out ∉ C ∪ {v} := by
        simp [hu_outC, Finset.ne_of_mem_erase hu_outS']
      obtain ⟨a, _, b, hb, haCv, hbCv, hab⟩ :=
        exists_adj_of_walk p (C ∪ {v}) (Or.inl hy₀C) hu_outCv
      have hbS : b ∈ S := hp b hb
      have hbv : b ≠ v := fun h' => hbCv (Or.inr h')
      have hbS' : b ∈ S' := Finset.mem_erase.mpr ⟨hbv, hbS⟩
      have hbC : b ∉ C := fun h' => hbCv (Or.inl h')
      have hav : a = v := by
        rcases haCv with haC | hav
        · exact absurd (hC_closed a haC b hbS' hab) hbC
        · exact hav
      rw [hav] at hab
      exact ⟨b, hbS', hbC, hab⟩
    obtain ⟨z, hzS', hzC, hvz⟩ := hz_ex
    obtain ⟨pw, hpw⟩ := hw₁C
    obtain ⟨x, hx, y, hy, hvx, hvy, hxy⟩ :=
      exists_adj_of_walk pw.reverse {t | H.Adj v t} hvw₁ hvy₀
    rw [Walk.support_reverse, List.mem_reverse] at hx hy
    have hyS' : y ∈ S' := hpw y hy
    have hxC : x ∈ C :=
      ⟨pw.takeUntil x hx, fun t ht => hpw t (Walk.support_takeUntil_subset_support pw hx ht)⟩
    have hyC : y ∈ C :=
      ⟨pw.takeUntil y hy, fun t ht => hpw t (Walk.support_takeUntil_subset_support pw hy ht)⟩
    have hzx : ¬ H.Adj z x := fun h' => hzC (hC_closed x hxC z hzS' h'.symm)
    have hzy : ¬ H.Adj z y := fun h' => hzC (hC_closed y hyC z hzS' h'.symm)
    have hne_zx : z ≠ x := fun h' => hzC (h' ▸ hxC)
    have hne_zy : z ≠ y := fun h' => hzC (h' ▸ hyC)
    have hne_vy : v ≠ y := (Finset.ne_of_mem_erase hyS').symm
    exact hP4 z v x y (isInducedPath_four_mk hvz.symm hvx hxy hzx hzy hvy hne_zx hne_zy hne_vy)
  have seinsche : ∀ (n : ℕ) (S : Finset α),
      (∀ a b c d : α, ¬ G.isInducedPath [a, b, c, d]) →
      S.card = n → 2 ≤ S.card → IsConnOn G S → ¬ IsConnOn Gᶜ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hP4 hcard h2 hconnG hconnGc
      by_cases h3 : 3 ≤ S.card
      · obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hcard' : (S.erase v).card < n := by
          rw [Finset.card_erase_of_mem hvS]; omega
        have h2' : 2 ≤ (S.erase v).card := by
          rw [Finset.card_erase_of_mem hvS]; omega
        by_cases hG' : IsConnOn G (S.erase v)
        · have hnotGc' : ¬ IsConnOn Gᶜ (S.erase v) :=
            ih (S.erase v).card hcard' (S.erase v) hP4 rfl h2' hG'
          have hP4c : ∀ a b c d : α, ¬ Gᶜ.isInducedPath [a, b, c, d] := fun a b c d h' => by
            have h'' := isInducedPath_four_compl h'
            rw [compl_compl] at h''
            exact hP4 c a d b h''
          have hconnGcc : IsConnOn Gᶜᶜ S := by simpa using hconnG
          exact seinsche_step Gᶜ hP4c S v hvS h3 hconnGc hconnGcc hnotGc'
        · exact seinsche_step G hP4 S v hvS h3 hconnG hconnGc hG'
      · have hcard2 : S.card = 2 := by omega
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard2
        obtain ⟨p, hp⟩ := hconnG u (by simp) v (by simp)
        obtain ⟨a, _, b, hb, haU, hbU, hab⟩ :=
          exists_adj_of_walk p {u} (Set.mem_singleton u) (by simp [huv.symm])
        have hau : a = u := haU
        have hbv : b = v := by
          have := hp b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact absurd rfl hbU
          · rfl
        rw [hau, hbv] at hab
        obtain ⟨q, hq⟩ := hconnGc u (by simp) v (by simp)
        obtain ⟨a', _, b', hb', ha'U, hb'U, hab'⟩ :=
          exists_adj_of_walk q {u} (Set.mem_singleton u) (by simp [huv.symm])
        have ha'u : a' = u := ha'U
        have hb'v : b' = v := by
          have := hq b' hb'
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact absurd rfl hb'U
          · rfl
        rw [ha'u, hb'v] at hab'
        exact hab'.2 hab
  have exists_isPathCover : ∀ (H : SimpleGraph α), ∃ P : Finset (Finset α), H.IsPathCover P := by
    intro H
    refine ⟨Finset.univ.image (fun v : α => ({v} : Finset α)), ?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      rcases Finset.mem_image.mp hs1 with ⟨v1, _, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨v2, _, rfl⟩
      have hv : v1 ≠ v2 := fun h' => hne (by rw [h'])
      exact Finset.disjoint_singleton.mpr hv
    · intro v _
      exact Finset.mem_biUnion.mpr ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v),
        Finset.mem_singleton_self v⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨v, _, rfl⟩
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  have one_le_pathCoverNumber : ∀ (H : SimpleGraph α), 1 ≤ H.pathCoverNumber := by
    intro H
    have hne : { k | ∃ P : Finset (Finset α), P.card = k ∧ H.IsPathCover P }.Nonempty := by
      obtain ⟨P, hP⟩ := exists_isPathCover H
      exact ⟨P.card, P, rfl, hP⟩
    obtain ⟨P, hPcard, _, hcov, _⟩ := Nat.sInf_mem hne
    by_contra hlt
    have hzero : P.card = 0 := by rw [hPcard]; change H.pathCoverNumber = 0; omega
    rw [Finset.card_eq_zero] at hzero
    subst hzero
    obtain ⟨v, _, _⟩ := exists_pair_ne α
    have := hcov (Finset.mem_univ v)
    simp at this
  have h1 : 1 ≤ Gᶜ.pathCoverNumber := one_le_pathCoverNumber Gᶜ
  have hpos : (0 : ℝ) < (Gᶜ.pathCoverNumber : ℝ) := by
    exact_mod_cast (by omega : 0 < Gᶜ.pathCoverNumber)
  rw [div_le_iff₀ hpos]
  have hnat : 4 ≤ G.path * Gᶜ.pathCoverNumber := by
    by_cases h4 : 4 ≤ G.path
    · exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul h4 h1)
    · have hP4 : ∀ a b c d : α, ¬ G.isInducedPath [a, b, c, d] := fun a b c d hl => by
        have hle := SimpleGraph.length_le_path_of_isInducedPath G [a, b, c, d] hl
        simp at hle
        omega
      have hconnG : IsConnOn G Finset.univ := fun u _ v _ => by
        obtain ⟨p⟩ := h u v
        exact ⟨p, fun w _ => Finset.mem_univ w⟩
      have hnotGc : ¬ Gᶜ.Connected := fun hc => by
        have hconnGc : IsConnOn Gᶜ Finset.univ := fun u _ v _ => by
          obtain ⟨p⟩ := hc u v
          exact ⟨p, fun w _ => Finset.mem_univ w⟩
        have hcard2 : 2 ≤ (Finset.univ : Finset α).card := by
          have := Fintype.one_lt_card (α := α)
          simp only [Finset.card_univ]
          omega
        exact seinsche (Finset.univ : Finset α).card Finset.univ hP4 rfl hcard2 hconnG hconnGc
      have h2p : 2 ≤ G.path := by
        obtain ⟨u, v, huv⟩ := exists_pair_ne α
        obtain ⟨p⟩ := h u v
        cases p with
        | nil => exact absurd rfl huv
        | @cons _ w _ hadj _ =>
          have hl : G.isInducedPath [u, w] := by
            refine ⟨?_, ?_⟩
            · simp [hadj.ne]
            · intro i j
              fin_cases i <;> fin_cases j <;> simp [hadj, hadj.symm]
          simpa using SimpleGraph.length_le_path_of_isInducedPath G [u, w] hl
      have h2c : 2 ≤ Gᶜ.pathCoverNumber := by
        have hne : { k | ∃ P : Finset (Finset α), P.card = k ∧ Gᶜ.IsPathCover P }.Nonempty := by
          obtain ⟨P, hP⟩ := exists_isPathCover Gᶜ
          exact ⟨P.card, P, rfl, hP⟩
        obtain ⟨P, hPcard, _, hcov, hpaths⟩ := Nat.sInf_mem hne
        by_contra hlt
        have hcard1 : P.card = 1 := by rw [hPcard]; change Gᶜ.pathCoverNumber = 1; omega
        obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hcard1
        obtain ⟨u, v, p, _, hs⟩ := hpaths s (Finset.mem_singleton_self s)
        apply hnotGc
        refine SimpleGraph.Connected.mk fun x y => ?_
        have hx : x ∈ p.support := by
          have := hcov (Finset.mem_univ x)
          simp [hs] at this
          exact this
        have hy : y ∈ p.support := by
          have := hcov (Finset.mem_univ y)
          simp [hs] at this
          exact this
        exact ⟨(p.takeUntil x hx).reverse.append (p.takeUntil y hy)⟩
      exact le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul h2p h2c)
  exact_mod_cast hnat

end WrittenOnTheWallII.GraphConjecture137
