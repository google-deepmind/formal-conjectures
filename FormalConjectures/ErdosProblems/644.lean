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
# Erdős Problem 644

*References:*
- [erdosproblems.com/644](https://www.erdosproblems.com/644)
- [EFKT92] Erdős, P. and Fon-Der-Flaass, D. and Kostochka, A. V. and Tuza, Zs., Small transversals in
  uniform hypergraphs. Siberian Adv. Math. (1992), 82-88.
- [FKW99] Fon-Der-Flaass, D. G. and Kostochka, A. V. and Woodall, D. R., Transversals in uniform
  hypergraphs with property (7,2). Discrete Math. 207 (1999), 277-284.
-/

@[expose] public section

namespace Erdos644

open Filter Asymptotics

/-- For $r \geq 3$, the transversal bound satisfies $f(k,r) \leq 2k$. -/
@[category textbook, AMS 5]
theorem erdos_644.variants.elementary_upper_bound (k r : ℕ) (hr : 3 ≤ r) :
    Hypergraph.subfamilyTransversalBound k r 2 ≤ ((2 * k : ℕ) : ℕ∞) := by
  classical
  unfold Hypergraph.subfamilyTransversalBound
  refine iInf_le_of_le (2 * k) (iInf_le_of_le ?_ le_rfl)
  intro V F hu hl
  have hthree {e f g : Finset V} (he : e ∈ F) (hf : f ∈ F) (hg : g ∈ F)
      (hef : Disjoint e f) (heg : Disjoint e g) (hfg : Disjoint f g) : False := by
    obtain ⟨S, hS, hhit⟩ := hl {e, f, g} (by
      simpa only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff] using And.intro he (And.intro hf hg))
      (Finset.card_le_three.trans hr)
    obtain ⟨x, hxS, hxe⟩ := hhit e (by simp)
    obtain ⟨y, hyS, hyf⟩ := hhit f (by simp)
    obtain ⟨z, hzS, hzg⟩ := hhit g (by simp)
    have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hef hxe (h.symm ▸ hyf)
    have hxz : x ≠ z := fun h ↦ Finset.disjoint_left.mp heg hxe (h.symm ▸ hzg)
    have hyz : y ≠ z := fun h ↦ Finset.disjoint_left.mp hfg hyf (h.symm ▸ hzg)
    have := Finset.card_le_card (show {x, y, z} ⊆ S by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro hxS (And.intro hyS hzS))
    simp [hxy, hxz, hyz] at this
    omega
  by_cases hF : F.Nonempty
  · obtain ⟨e, he⟩ := hF
    by_cases hall : ∀ f ∈ F, ¬ Disjoint e f
    · refine ⟨e, by rw [hu e he]; omega, ?_⟩
      intro f hf
      simpa [Finset.not_disjoint_iff] using hall f hf
    · push Not at hall
      obtain ⟨f, hf, hef⟩ := hall
      refine ⟨e ∪ f, (Finset.card_union_le e f).trans (by rw [hu e he, hu f hf]; omega), ?_⟩
      intro g hg
      by_contra h
      have heg : Disjoint e g := Finset.disjoint_left.mpr (by
        intro x hxe hxg
        exact h ⟨x, Finset.mem_union_left f hxe, hxg⟩)
      have hfg : Disjoint f g := Finset.disjoint_left.mpr (by
        intro x hxf hxg
        exact h ⟨x, Finset.mem_union_right e hxf, hxg⟩)
      exact hthree he hf hg hef heg hfg
  · exact ⟨∅, by simp, fun e he ↦ (hF ⟨e, he⟩).elim⟩

/-- The extremal parameter is finite, so its conversion to $\mathbb{N}$ loses no value. -/
@[category test, AMS 5]
theorem transversalBound_lt_top (k r : ℕ) (hr : 3 ≤ r) :
    Hypergraph.subfamilyTransversalBound k r 2 < ⊤ :=
  lt_of_le_of_lt (erdos_644.variants.elementary_upper_bound k r hr)
    (ENat.natCast_lt_top (2 * k))

/-- For $r \geq 3$, the extremal transversal parameter $f(k, r)$ is nondecreasing in $k$. -/
@[category test, AMS 5]
theorem erdos_644.variants.mono_k {k₁ k₂ r : ℕ} (hr : 3 ≤ r) (hk : k₁ ≤ k₂) :
    (Hypergraph.subfamilyTransversalBound k₁ r 2).toNat ≤
      (Hypergraph.subfamilyTransversalBound k₂ r 2).toNat :=
  ENat.toNat_le_toNat (Hypergraph.subfamilyTransversalBound_mono_k hk)
    (transversalBound_lt_top k₂ r hr).ne

/-- For every $r \geq 3$, $f(1, r) = 2$. -/
@[category test, AMS 5]
theorem erdos_644.variants.one_left (r : ℕ) (hr : 3 ≤ r) :
    Hypergraph.subfamilyTransversalBound 1 r 2 = 2 := by
  refine le_antisymm (by simpa using erdos_644.variants.elementary_upper_bound 1 r hr) ?_
  refine Hypergraph.le_subfamilyTransversalBound_of_witness (b := 2) (Fin 2) {e | e.card = 1}
    (fun _ he ↦ he) ?_ ?_
  · intro E hEF _
    refine ⟨Finset.univ, by simp, fun e heE ↦ ?_⟩
    have hpos : 0 < e.card := by have : e.card = 1 := hEF heE; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, Finset.mem_univ v, hv⟩
  · rintro b' hb' ⟨S, hSb', hhit⟩
    have hlt : S.card < (Finset.univ : Finset (Fin 2)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    have hne : ((Finset.univ : Finset (Fin 2)) \ S).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact (not_le_of_gt hlt) (Finset.card_le_card hemp)
    obtain ⟨v, hv⟩ := hne
    obtain ⟨w, hwS, hwv⟩ := hhit {v} (Finset.card_singleton v)
    exact (Finset.mem_sdiff.mp hv).2 ((Finset.mem_singleton.mp hwv) ▸ hwS)

/--
Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] proved that $f(k, 3) = 2k$ for all $k \geq 1$.
-/
@[category research solved, AMS 5]
theorem erdos_644.variants.r_eq_three (k : ℕ) (hk : 1 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 3 2 = ((2 * k : ℕ) : ℕ∞) := by
  refine le_antisymm (erdos_644.variants.elementary_upper_bound k 3 le_rfl) ?_
  refine Hypergraph.le_subfamilyTransversalBound_of_witness (b := 2 * k)
    (Fin (3 * k - 1)) {e | e.card = k} (fun _ he ↦ he) ?_ ?_
  · intro E hEF hE3
    by_contra hno
    have hEne : E.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      exact hno ⟨∅, by simp, by simp⟩
    obtain ⟨e₁, he₁⟩ := hEne
    have hpos₁ : 0 < e₁.card := by have : e₁.card = k := hEF he₁; omega
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp hpos₁
    have ⟨e₂, he₂, hx₁e₂⟩ : ∃ e ∈ E, x₁ ∉ e := by
      by_contra! hall
      exact hno ⟨{x₁}, by simp, fun e he ↦ ⟨x₁, by simp, hall e he⟩⟩
    have hpos₂ : 0 < e₂.card := by have : e₂.card = k := hEF he₂; omega
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp hpos₂
    have ⟨e₃, he₃, hx₁e₃, hx₂e₃⟩ : ∃ e ∈ E, x₁ ∉ e ∧ x₂ ∉ e := by
      by_contra! hall
      refine hno ⟨{x₁, x₂}, Finset.card_le_two, fun e he ↦ ?_⟩
      by_cases hx : x₁ ∈ e
      · exact ⟨x₁, by simp, hx⟩
      · exact ⟨x₂, by simp, hall e he hx⟩
    have he₁₂ : e₁ ≠ e₂ := fun h ↦ hx₁e₂ (h ▸ hx₁)
    have he₁₃ : e₁ ≠ e₃ := fun h ↦ hx₁e₃ (h ▸ hx₁)
    have he₂₃ : e₂ ≠ e₃ := fun h ↦ hx₂e₃ (h ▸ hx₂)
    have hEeq : E = {e₁, e₂, e₃} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl; exact he₁; exact he₂; exact he₃
      · simpa [he₁₂, he₁₃, he₂₃] using hE3
    have hdisj {a b c : Finset (Fin (3 * k - 1))} (hc : c ∈ E)
        (hcov : ∀ e ∈ E, e = a ∨ e = b ∨ e = c) : Disjoint a b := by
      by_contra hnd
      obtain ⟨u, hua, hub⟩ := Finset.not_disjoint_iff.mp hnd
      have hposc : 0 < c.card := by have : c.card = k := hEF hc; omega
      obtain ⟨w, hwc⟩ := Finset.card_pos.mp hposc
      refine hno ⟨{u, w}, Finset.card_le_two, fun e he ↦ ?_⟩
      rcases hcov e he with rfl | rfl | rfl
      · exact ⟨u, by simp, hua⟩
      · exact ⟨u, by simp, hub⟩
      · exact ⟨w, by simp, hwc⟩
    have hd₁₂ : Disjoint e₁ e₂ := hdisj he₃ fun e he ↦ by simpa [hEeq] using he
    have hd₁₃ : Disjoint e₁ e₃ := hdisj he₂ fun e he ↦ by
      rw [hEeq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    have hd₂₃ : Disjoint e₂ e₃ := hdisj he₁ fun e he ↦ by
      rw [hEeq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have hcard : ((e₁ ∪ e₂) ∪ e₃).card = 3 * k := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd₁₃, hd₂₃⟩),
        Finset.card_union_of_disjoint hd₁₂, hEF he₁, hEF he₂, hEF he₃]
      omega
    have hle : ((e₁ ∪ e₂) ∪ e₃).card ≤ 3 * k - 1 := by
      simpa using Finset.card_le_univ ((e₁ ∪ e₂) ∪ e₃)
    omega
  · rintro b' hb' ⟨S, hSb', hhit⟩
    have hunion : (Finset.univ : Finset (Fin (3 * k - 1))) \ S ∪ S = Finset.univ :=
      Finset.sdiff_union_of_subset (Finset.subset_univ S)
    have hle : 3 * k - 1 ≤ ((Finset.univ : Finset (Fin (3 * k - 1))) \ S).card + S.card := by
      have := Finset.card_union_le ((Finset.univ : Finset (Fin (3 * k - 1))) \ S) S
      rw [hunion, Finset.card_univ, Fintype.card_fin] at this
      exact this
    obtain ⟨e, he_sub, he_card⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (3 * k - 1))) \ S)
        (n := k) (by omega)
    obtain ⟨v, hvS, hve⟩ := hhit e he_card
    exact (Finset.mem_sdiff.mp (he_sub hve)).2 hvS

/--
Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] proved that
$f(k, 4) = \lfloor \frac{3}{2}k \rfloor$ for all $k \geq 2$.
-/
@[category research solved, AMS 5]
theorem erdos_644.variants.r_eq_four (k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 4 2 = ((3 * k / 2 : ℕ) : ℕ∞) := by
  sorry

/--
Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] proved that
$f(k, 5) = \lfloor \frac{5}{4}k \rfloor$ for all $k \geq 3$.
-/
@[category research solved, AMS 5]
theorem erdos_644.variants.r_eq_five (k : ℕ) (hk : 3 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 5 2 = ((5 * k / 4 : ℕ) : ℕ∞) := by
  sorry

/--
At the boundary $k = 2$, $f(2, 5) = 3 > \lfloor \frac{5 \cdot 2}{4} \rfloor = 2$, showing that
the hypothesis $k \geq 3$ in `erdos_644.variants.r_eq_five` is sharp.
-/
@[category test, AMS 5]
theorem erdos_644.variants.two_five :
    Hypergraph.subfamilyTransversalBound 2 5 2 = 3 := by
  classical
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le 3 (iInf_le_of_le ?_ le_rfl)
    intro V F hu hl
    by_contra hno
    have hmiss {S : Finset V} (hS : S.card ≤ 3) : ∃ e ∈ F, Disjoint S e := by
      by_contra! hall
      exact hno ⟨S, hS, fun e he ↦ Finset.not_disjoint_iff.mp (hall e he)⟩
    obtain ⟨A₁, h₁, _⟩ := hmiss (S := ∅) (by simp)
    obtain ⟨A₂, h₂, hd₁₂⟩ := hmiss (S := A₁) (by rw [hu A₁ h₁]; omega)
    obtain ⟨y₀, y₁, hy_ne, hA₂⟩ := Finset.card_eq_two.mp (hu A₂ h₂)
    obtain ⟨A₃, h₃, hd₃⟩ := hmiss (S := insert y₀ A₁)
      ((Finset.card_insert_le _ _).trans (by rw [hu A₁ h₁]))
    obtain ⟨A₄, h₄, hd₄⟩ := hmiss (S := insert y₁ A₁)
      ((Finset.card_insert_le _ _).trans (by rw [hu A₁ h₁]))
    obtain ⟨S, hScard, hhit⟩ := hl {A₁, A₂, A₃, A₄}
      (by
        intro e he
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl | rfl <;> assumption)
      (by
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        exact Finset.card_le_three.trans (by omega))
    obtain ⟨u, huS, huA₁⟩ := hhit A₁ (by simp)
    obtain ⟨w, hwS, hwA₂⟩ := hhit A₂ (by simp)
    have hne : u ≠ w := fun h ↦ Finset.disjoint_left.mp hd₁₂ huA₁ (h.symm ▸ hwA₂)
    have hSeq : S = {u, w} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by simpa [hne] using hScard)).symm
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [hA₂] at hwA₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwA₂
    rcases hwA₂ with rfl | rfl
    · obtain ⟨z, hzS, hzA₃⟩ := hhit A₃ (by simp)
      rw [hSeq] at hzS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl
      · exact Finset.disjoint_left.mp hd₃ (Finset.mem_insert_of_mem huA₁) hzA₃
      · exact Finset.disjoint_left.mp hd₃ (Finset.mem_insert_self z A₁) hzA₃
    · obtain ⟨z, hzS, hzA₄⟩ := hhit A₄ (by simp)
      rw [hSeq] at hzS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl
      · exact Finset.disjoint_left.mp hd₄ (Finset.mem_insert_of_mem huA₁) hzA₄
      · exact Finset.disjoint_left.mp hd₄ (Finset.mem_insert_self z A₁) hzA₄
  · refine Hypergraph.le_subfamilyTransversalBound_of_witness (b := 3) (Fin 4) {e | e.card = 2}
      (fun _ he ↦ he) ?_ ?_
    · intro E hEF hE5
      let P2 := (Finset.univ : Finset (Fin 4)).powersetCard 2
      let Bad := E.image fun e ↦ (Finset.univ : Finset (Fin 4)) \ e
      have hlt : Bad.card < P2.card := by
        have hP2 : P2.card = 6 := by decide
        exact lt_of_le_of_lt (Finset.card_image_le.trans hE5) (by omega)
      have hne : (P2 \ Bad).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact (not_le_of_gt hlt) (Finset.card_le_card hemp)
      obtain ⟨S, hS⟩ := hne
      have hScard : S.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hS).1).2
      refine ⟨S, by omega, fun e heE ↦ ?_⟩
      by_contra! hmiss
      have hsub : S ⊆ (Finset.univ : Finset (Fin 4)) \ e := fun v hvS ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hmiss v hvS⟩
      have hec : ((Finset.univ : Finset (Fin 4)) \ e).card = 2 := by
        have h1 : e ⊆ Finset.univ := Finset.subset_univ e
        have h2 := Finset.card_sdiff_add_card_eq_card h1
        have h3 : e.card = 2 := hEF heE
        have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
        omega
      have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact (Finset.mem_sdiff.mp hS).2 (hEq ▸ Finset.mem_image_of_mem _ heE)
    · rintro b' hb' ⟨S, hSb', hhit⟩
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      have h2 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
      have hge : 2 ≤ ((Finset.univ : Finset (Fin 4)) \ S).card := by omega
      obtain ⟨e, he_sub, he_card⟩ := Finset.exists_subset_card_eq hge
      obtain ⟨v, hvS, hve⟩ := hhit e he_card
      exact (Finset.mem_sdiff.mp (he_sub hve)).2 hvS

/--
Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] proved that $f(k, 6) = k$ for all $k \geq 2$.
-/
@[category research solved, AMS 5]
theorem erdos_644.variants.r_eq_six (k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 6 2 = (k : ℕ∞) := by
  sorry

/--
Fon-Der-Flaass, Kostochka, and Woodall [FKW99] proved that
$f(k, 7) \leq \lceil \frac{7}{8}k \rceil$ for all $k \geq 8$.
-/
@[category research solved, AMS 5]
theorem erdos_644.variants.seven_eighths_upper_bound (k : ℕ) (hk : 8 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 7 2 ≤ (((7 * k + 7) / 8 : ℕ) : ℕ∞) := by
  sorry

/--
Fon-Der-Flaass, Kostochka, and Woodall [FKW99] proved that $f(4m, 7) \geq 3m + 1$ for all
$m \geq 4$.
-/
@[category research solved, AMS 5]
theorem erdos_644.variants.four_m_lower_bound (m : ℕ) (hm : 4 ≤ m) :
    ((3 * m + 1 : ℕ) : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound (4 * m) 7 2 := by
  sorry

/--
Let $f(k,r)$ be minimal such that if $A_1,A_2,\ldots$ is a family of sets, all of size $k$, such
that for every collection of $r$ of the $A_is$ there is some pair $\{x,y\}$ which intersects all of
the $A_j$, then there is some set of size $f(k,r)$ which intersects all of the sets $A_i$. Is it
true that
$$f(k,7)=(1+o(1))\frac{3}{4}k?$$
-/
@[category research open, question, AMS 5]
theorem erdos_644.parts.i :
    (fun k ↦ ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ)) ~[atTop]
      (fun k ↦ (3 / 4 : ℝ) * k) := by
  sorry

/--
Is it true that for any $r\geq 3$ there exists some constant $c_r$ such that
$$f(k,r)=(1+o(1))c_rk?$$
-/
@[category research open, question, AMS 5]
theorem erdos_644.parts.ii :
    ∀ r : ℕ, 3 ≤ r → ∃ c : ℝ, 0 < c ∧
    (fun k ↦ ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ)) ~[atTop]
      (fun k ↦ c * k) := by
  sorry

end Erdos644
