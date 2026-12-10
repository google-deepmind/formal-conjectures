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
# Erdős Problem 1127

*References:*
- [erdosproblems.com/1127](https://www.erdosproblems.com/1127)
- [ErKa43] Erdős, P. and Kakutani, S., _On non-denumerable graphs_,
  Bull. Amer. Math. Soc. 49 (1943), 457–461.
- [Da72] Davies, R. O., _Partitioning the plane into denumerably many sets
  without repeated distances_, Proc. Cambridge Philos. Soc. 72 (1972), 179–183.
- [Ku87] Kunen, K., _Partitioning Euclidean space_,
  Math. Proc. Cambridge Philos. Soc. 102 (1987), 379–383.
- [Er81b] Erdős, P., _My Scottish Book ‘Problems’_, in *The Scottish Book*,
  pp. 31–32 (second-edition numbering).
-/

@[expose] public section

open Cardinal
open scoped Cardinal

namespace Erdos1127

/--
`Decomposable n` states that $\mathbb{R}^n$ can be decomposed into countably many
sets each of which has pairwise distinct distances (`PairwiseDistinctDistances`, from
`FormalConjecturesForMathlib.Geometry.Metric`).
-/
def Decomposable (n : ℕ) : Prop :=
  ∃ A : ℕ → Set (EuclideanSpace ℝ (Fin n)),
    (⋃ i, A i) = Set.univ ∧ ∀ i, PairwiseDistinctDistances (A i)

/--
**Erdős Problem 1127:**
Can $\mathbb{R}^n$ be decomposed into countably many sets such that all the
pairwise distances within each set are distinct?

The answer is independent of ZFC: it is yes under the continuum hypothesis
(Kunen [Ku87], building on Erdős–Kakutani [ErKa43] for $n = 1$ and
Davies [Da72] for $n = 2$), while Erdős and Hajnal showed that if the continuum
hypothesis fails then even a decomposition of $\mathbb{R}$ into countably many
such sets is impossible.
-/
@[category research solved, AMS 3 52]
theorem erdos_1127 : (𝔠 = ℵ_ 1) ↔ ∀ n : ℕ, Decomposable n := by
  sorry

/--
Kunen [Ku87] proved that, assuming the continuum hypothesis, $\mathbb{R}^n$ can be
decomposed into countably many sets within each of which all pairwise distances
are distinct, for every $n$.
-/
@[category research solved, AMS 3 52]
theorem erdos_1127.variants.kunen (hCH : 𝔠 = ℵ_ 1) : ∀ n, Decomposable n := by
  sorry

/--
Davies [Da72] proved that, assuming the continuum hypothesis, the plane
$\mathbb{R}^2$ can be decomposed into countably many sets without repeated
distances.
-/
@[category research solved, AMS 3 52]
theorem erdos_1127.variants.davies (hCH : 𝔠 = ℵ_ 1) : Decomposable 2 := by
  sorry

/--
Erdős and Kakutani [ErKa43] proved that the continuum hypothesis is equivalent
to the statement that $\mathbb{R} \setminus \{0\}$ is the union of countably many sets, each of
which is linearly independent over $\mathbb{Q}$. In particular, the continuum
hypothesis implies the case $n = 1$ of Erdős Problem 1127.
-/
@[category research solved, AMS 3 52]
theorem erdos_1127.variants.erdos_kakutani :
    (𝔠 = ℵ_ 1) ↔ ∃ A : ℕ → Set ℝ,
      (⋃ i, A i) = ({0} : Set ℝ)ᶜ ∧ ∀ i, LinearIndepOn ℚ id (A i) := by
  classical
  let α := (ℵ_ 1 : Cardinal.{0}).ord.ToType
  have hα_card : #α = ℵ_ 1 := by simp [α]
  have hα_ne : Nonempty α :=
    Cardinal.mk_ne_zero_iff.mp (by rw [hα_card]; exact (Cardinal.aleph_pos 1).ne')
  constructor
  · intro hCH
    have hCH0 : (𝔠 : Cardinal.{0}) = ℵ_ 1 := Cardinal.lift_inj.mp (by simpa using hCH)
    let b := Module.Basis.ofVectorSpace ℚ ℝ
    let ι := Module.Basis.ofVectorSpaceIndex ℚ ℝ
    have hι : #ι ≤ #α := by
      rw [hα_card]; exact (Cardinal.mk_subtype_le _).trans (by rw [Cardinal.mk_real, hCH0])
    obtain ⟨e⟩ := hι
    have hcnt : ∀ i : ι,
        Countable {f : ι →₀ ℚ // ∀ j ∈ f.support, e j ≤ e i} := fun i => by
      have hα_le : Countable {a : α // a ≤ e i} := by
        have hlt : #{a : α // a < e i} < ℵ_ 1 := by
          have h1 :
              (Ordinal.typein (α := (ℵ_ 1 : Cardinal.{0}).ord.ToType) (· < ·) (e i)).card <
                ℵ_ 1 :=
            Cardinal.lt_ord.mp
              ((Ordinal.typein_lt_type (α := (ℵ_ 1 : Cardinal.{0}).ord.ToType)
                (· < ·) (e i)).trans_eq (by simp))
          simpa [α, Ordinal.card_typein] using h1
        have hlt_cnt : Countable {a : α // a < e i} :=
          Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp hlt)
        refine Function.Surjective.countable (f := fun o : Option {a : α // a < e i} =>
          match o with | none => ⟨e i, le_rfl⟩ | some x => ⟨x.1, le_of_lt x.2⟩)
            fun ⟨a, ha⟩ => ?_
        rcases eq_or_lt_of_le ha with rfl | h
        · exact ⟨none, rfl⟩
        · exact ⟨some ⟨a, h⟩, rfl⟩
      have hι_le : Countable {j : ι // e j ≤ e i} :=
        Function.Injective.countable
          (f := fun j : {j : ι // e j ≤ e i} => (⟨e j.1, j.2⟩ : {a : α // a ≤ e i}))
          fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
      refine Function.Injective.countable
        (f := fun (f : {f : ι →₀ ℚ // ∀ j ∈ f.support, e j ≤ e i}) =>
          (Finsupp.onFinset
            (f.1.support.attach.image fun j => (⟨j.1, f.2 j.1 j.2⟩ : {j : ι // e j ≤ e i}))
            (fun (j : {j : ι // e j ≤ e i}) => f.1 j.1) fun j hj => by
              simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨j.1.1, j.1.2, Finsupp.mem_support_iff.mpr hj, rfl⟩ :
                {j : ι // e j ≤ e i} →₀ ℚ))
        fun f₁ f₂ h => ?_
      apply Subtype.ext; ext j
      by_cases hj : e j ≤ e i
      · simpa using DFunLike.congr_fun h ⟨j, hj⟩
      · have h1 : f₁.1 j = 0 := by
          by_contra h0; exact hj (f₁.2 j (Finsupp.mem_support_iff.mpr h0))
        have h2 : f₂.1 j = 0 := by
          by_contra h0; exact hj (f₂.2 j (Finsupp.mem_support_iff.mpr h0))
        rw [h1, h2]
    choose enum henum using fun i : ι => (hcnt i).exists_injective_nat
    have hmax : ∀ x : ℝ, x ≠ 0 → ∃ m ∈ (b.repr x).support,
        ∀ j ∈ (b.repr x).support, e j ≤ e m := fun x hx => by
      have hne : (b.repr x).support.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hx)
      obtain ⟨m, hm, hle⟩ := Finset.exists_max_image _ (fun j => e j) hne
      exact ⟨m, hm, hle⟩
    let col : ℝ → ℕ := fun x =>
      if hx : x ≠ 0 then
        let m := (hmax x hx).choose
        enum m ⟨b.repr x, (hmax x hx).choose_spec.2⟩
      else 0
    refine ⟨fun n => {x : ℝ | x ≠ 0 ∧ col x = n}, ?_, fun n => ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨col x, hx, rfl⟩⟩
    · rw [linearIndepOn_iff]
      intro l hl hsum
      by_contra hl0
      have hne : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl0
      have hmem : ∀ x ∈ l.support, x ≠ 0 ∧ col x = n := fun x hx => hl hx
      let top : {x // x ∈ l.support} → α := fun x => e (hmax x.1 (hmem x.1 x.2).1).choose
      obtain ⟨⟨x₀, hx₀⟩, _, htop⟩ :=
        Finset.exists_max_image l.support.attach top hne.attach
      have hx₀0 : x₀ ≠ 0 := (hmem x₀ hx₀).1
      set m₀ := (hmax x₀ hx₀0).choose
      have hm₀_spec := (hmax x₀ hx₀0).choose_spec
      have hcoeff : ∀ x ∈ l.support, x ≠ x₀ → b.repr x m₀ = 0 := fun x hx hxx₀ => by
        have hx0 : x ≠ 0 := (hmem x hx).1
        set m := (hmax x hx0).choose
        have hle : e m ≤ e m₀ := htop ⟨x, hx⟩ (Finset.mem_attach _ _)
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso
          have hm_eq : m = m₀ := e.injective heq
          have hcol_eq : col x = col x₀ := (hmem x hx).2.trans (hmem x₀ hx₀).2.symm
          simp only [col, dif_pos hx0, dif_pos hx₀0] at hcol_eq
          have hinj_col : ∀ {m₁ m₂ : ι} {h₁ h₂}, m₁ = m₂ →
              enum m₁ ⟨b.repr x, h₁⟩ = enum m₂ ⟨b.repr x₀, h₂⟩ →
              b.repr x = b.repr x₀ := by
            rintro m₁ _ h₁ h₂ rfl he; exact congrArg Subtype.val (henum m₁ he)
          exact hxx₀ (b.repr.injective (hinj_col hm_eq hcol_eq))
        · by_contra h0
          exact not_le_of_gt hlt ((hmax x hx0).choose_spec.2 m₀ (Finsupp.mem_support_iff.mpr h0))
      have h0 := congrArg (fun r : ℝ => b.repr r m₀) hsum
      rw [map_zero, Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum_apply,
        Finsupp.sum, Finset.sum_eq_single x₀] at h0
      · simp only [id_eq, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h0
        exact mul_ne_zero (Finsupp.mem_support_iff.mp hx₀)
          (Finsupp.mem_support_iff.mp hm₀_spec.1) h0
      · intro x hx hxx₀
        simp only [id_eq, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          hcoeff x hx hxx₀, mul_zero]
      · intro h; exact absurd hx₀ h
  · rintro ⟨A, hU, hind⟩
    suffices hCH0 : (𝔠 : Cardinal.{0}) = ℵ_ 1 by
      simpa using congrArg Cardinal.lift.{_, 0} hCH0
    have hle : (ℵ_ 1 : Cardinal.{0}) ≤ 𝔠 := Cardinal.aleph_one_le_continuum
    refine le_antisymm ?_ hle
    by_contra hlt; push Not at hlt
    have hαR : #α ≤ #ℝ := by rw [hα_card, Cardinal.mk_real]; exact hle
    obtain ⟨g⟩ := hαR
    have hcol_ex : ∀ r : ℝ, r ≠ 0 → ∃ n, r ∈ A n := fun r hr => by
      have : r ∈ ⋃ i, A i := by rw [hU]; exact hr
      exact Set.mem_iUnion.mp this
    let col : ℝ → ℕ := fun r => if hr : r ≠ 0 then (hcol_ex r hr).choose else 0
    have hpair : ∀ y : ℝ, ∃ a b : α, a ≠ b ∧ g a + y ≠ 0 ∧ g b + y ≠ 0 ∧
        col (g a + y) = col (g b + y) := fun y => by
      let S := {a : α // g a + y ≠ 0}
      have hS_not_cnt : ¬ Countable S := by
        intro hS
        have hle1 : #S ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hS
        have hcov : #α ≤ #S + 1 := by
          have : #α ≤ #(Option S) := Cardinal.mk_le_of_surjective
            (f := fun o : Option S => match o with
              | none => if h : ∃ a : α, g a + y = 0 then h.choose else hα_ne.some
              | some s => s.1) fun a => by
            by_cases ha : g a + y = 0
            · refine ⟨none, ?_⟩
              have hex : ∃ a' : α, g a' + y = 0 := ⟨a, ha⟩
              simp only [hex, ↓reduceDIte]
              exact g.injective (by linarith [hex.choose_spec])
            · exact ⟨some ⟨a, ha⟩, rfl⟩
          simpa using this
        have hlt1 : #S + 1 < ℵ_ 1 := by
          calc #S + 1 ≤ ℵ₀ + 1 := add_le_add hle1 le_rfl
            _ = ℵ₀ := Cardinal.add_one_eq le_rfl
            _ < ℵ_ 1 := Cardinal.aleph0_lt_aleph_one
        exact not_lt_of_ge (hα_card ▸ hcov) hlt1
      have hnot_inj : ¬ Function.Injective (fun s : S => col (g s.1 + y)) := fun hinj =>
        hS_not_cnt (hinj.countable)
      rw [Function.Injective] at hnot_inj; push Not at hnot_inj
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hcol, hne⟩ := hnot_inj
      exact ⟨a, b, fun h => hne (Subtype.ext h), ha, hb, hcol⟩
    let φ : ℝ → α × α × ℕ := fun y =>
      let a := (hpair y).choose
      let b := (hpair y).choose_spec.choose
      (a, b, col (g a + y))
    have hcard_prod : #(α × α × ℕ) < #ℝ := by
      simp only [Cardinal.mk_prod, Cardinal.lift_id, hα_card, Cardinal.mk_nat, Cardinal.mk_real]
      have h1 : (ℵ_ 1 : Cardinal.{0}) * ℵ₀ = ℵ_ 1 :=
        Cardinal.mul_eq_left (by simp) (by simp) Cardinal.aleph0_ne_zero
      have h2 : (ℵ_ 1 : Cardinal.{0}) * ℵ_ 1 = ℵ_ 1 :=
        Cardinal.mul_eq_left (by simp) le_rfl (Cardinal.aleph_pos 1).ne'
      rw [h1, h2]; exact hlt
    have hnot_inj : ¬ Function.Injective φ := fun hinj =>
      not_lt_of_ge (Cardinal.mk_le_of_injective hinj) hcard_prod
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨y₁, y₂, hφ, hyne⟩ := hnot_inj
    set a := (hpair y₁).choose
    set b := (hpair y₁).choose_spec.choose
    have hspec₁ := (hpair y₁).choose_spec.choose_spec
    have ha_eq : (hpair y₂).choose = a := (congrArg Prod.fst hφ).symm
    have hb_eq : (hpair y₂).choose_spec.choose = b := (congrArg (fun p => p.2.1) hφ).symm
    have hcol_eq : col (g (hpair y₂).choose + y₂) = col (g a + y₁) :=
      (congrArg (fun p => p.2.2) hφ).symm
    obtain ⟨_, h2a, h2b, h2c⟩ := (hpair y₂).choose_spec.choose_spec
    rw [hb_eq] at h2b h2c
    rw [ha_eq] at h2a h2c hcol_eq
    have hmem : ∀ {x : ℝ}, x ≠ 0 → x ∈ A (col x) := fun {x} hx => by
      simpa [col, hx] using (hcol_ex x hx).choose_spec
    set n := col (g a + y₁)
    have hm1 : g a + y₁ ∈ A n := hmem hspec₁.2.1
    have hm2 : g b + y₁ ∈ A n := by
      rw [show n = col (g b + y₁) from hspec₁.2.2.2]; exact hmem hspec₁.2.2.1
    have hm3 : g a + y₂ ∈ A n := by
      rw [show n = col (g a + y₂) from hcol_eq.symm]; exact hmem h2a
    have hm4 : g b + y₂ ∈ A n := by
      rw [show n = col (g b + y₂) from hcol_eq.symm.trans h2c]; exact hmem h2b
    let ℓ : ℝ →₀ ℚ := Finsupp.single (g a + y₁) 1 - Finsupp.single (g b + y₁) 1 -
      Finsupp.single (g a + y₂) 1 + Finsupp.single (g b + y₂) 1
    have hsupp : (ℓ.support : Set ℝ) ⊆ A n := by
      intro x hx
      have hx' : ℓ x ≠ 0 := Finsupp.mem_support_iff.mp hx
      by_contra hnot
      have h1 : g a + y₁ ≠ x := fun h => hnot (h ▸ hm1)
      have h2 : g b + y₁ ≠ x := fun h => hnot (h ▸ hm2)
      have h3 : g a + y₂ ≠ x := fun h => hnot (h ▸ hm3)
      have h4 : g b + y₂ ≠ x := fun h => hnot (h ▸ hm4)
      simp [ℓ, h1, h2, h3, h4] at hx'
    have hzero : Finsupp.linearCombination ℚ id ℓ = 0 := by
      simp [ℓ, map_add, map_sub, Finsupp.linearCombination_single]; ring
    have hℓ0 := (linearIndepOn_iff.mp (hind n)) ℓ hsupp hzero
    have heval : ℓ (g a + y₁) = 0 := by rw [hℓ0]; rfl
    have hne12 : g b + y₁ ≠ g a + y₁ := fun h => hspec₁.1 (g.injective (by linarith))
    have hne13 : g a + y₂ ≠ g a + y₁ := fun h => hyne (by linarith)
    simp only [ℓ, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply, ↓reduceIte, hne12, hne13] at heval
    split_ifs at heval <;> norm_num at heval

/--
Erdős and Hajnal proved that if the continuum hypothesis fails, then in any
decomposition of $\mathbb{R}$ into countably many sets, one of the sets contains
four points determining only four distances. In particular, $\mathbb{R}$ cannot
be decomposed into countably many sets within each of which all pairwise
distances are distinct.
-/
@[category research solved, AMS 3 52]
theorem erdos_1127.variants.erdos_hajnal (hCH : ℵ_ 1 < 𝔠) :
    ¬ ∃ A : ℕ → Set ℝ,
      (⋃ i, A i) = Set.univ ∧ ∀ i, PairwiseDistinctDistances (A i) := by
  sorry

/--
The case $n = 0$ is trivially true: $\mathbb{R}^0$ is a single point, so the
distinct-distance condition holds vacuously.
-/
@[category test, AMS 52]
theorem erdos_1127.variants.decomposable_zero : Decomposable 0 := by
  refine ⟨fun _ => Set.univ, Set.iUnion_const _, fun i x _ y _ z _ w _ hxy _ _ => ?_⟩
  exact absurd (Subsingleton.elim x y) hxy

end Erdos1127
