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
# Erdős Problem 877

*References:*
- [erdosproblems.com/877](https://www.erdosproblems.com/877)
- [CaEr90] Cameron, P. J. and Erdős, P., _On the number of sets of integers with various
  properties_. (1990), 61-79.
- [Er98] Erdős, Paul, _Some of my new and almost new problems and results in combinatorial number
  theory_. Number theory (Eger, 1996) (1998), 169-180.
- [LuSc01] Łuczak, Tomasz and Schoen, Tomasz, _On the number of maximal sum-free sets_. Proc.
  Amer. Math. Soc. (2001), 2205--2207.
- [BLST15] Balogh, József and Liu, Hong and Sharifzadeh, Maryam and Treglown, Andrew, _The
  number of maximal sum-free subsets of integers_. Proc. Amer. Math. Soc. (2015), 4713--4721.
- [BLST18] Balogh, József and Liu, Hong and Sharifzadeh, Maryam and Treglown, Andrew, _Sharp
  bound on the number of maximal sum-free subsets of integers_. J. Eur. Math. Soc. (JEMS) (2018),
  1885--1911.
-/

@[expose] public section

open Filter Asymptotics Real

namespace Erdos877

/-- `A` is a maximal sum-free subset of `{1, …, n}`. -/
def IsMaximalSumFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ IsSumFree (A : Set ℕ) ∧
    ∀ B ⊆ Finset.Icc 1 n, IsSumFree (B : Set ℕ) → A ⊆ B → A = B

open scoped Classical in
/-- `fm n` counts the number of maximal sum-free subsets $A\subseteq\{1,\ldots,n\}$. -/
noncomputable def fm (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun A : Finset ℕ ↦ IsMaximalSumFree n A).card

set_option linter.style.formal_proof_palomar false in
/--
Let $f_m(n)$ count the number of maximal sum-free subsets $A\subseteq\{1,\ldots,n\}$ - that is,
there are no solutions to $a=b+c$ in $A$ and $A$ is maximal with this property. Estimate $f(n)$
- is it true that $f_m(n)=o(2^{n/2})$?

A problem of Cameron and Erdős. Łuczak and Schoen [LuSc01] proved that there exists a constant
$c<1/2$ such that $f_m(n)<2^{cn}$, resolving this question. Balogh, Liu, Sharifzadeh, and
Treglown [BLST15] proved that $f_m(n)=2^{(\frac{1}{4}+o(1))n}$.

See [748](https://www.erdosproblems.com/748) for the non-maximal case.
-/
@[category research solved, question, AMS 5 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos877.lean#L170"]
theorem erdos_877 :
    (fun n : ℕ ↦ (fm n : ℝ)) =o[atTop] fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 2) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Łuczak and Schoen [LuSc01] proved that there exists a constant $c<1/2$ such that
$f_m(n)<2^{cn}$ for all large $n$. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos877.lean#L127"]
theorem erdos_877.variants.luczak_schoen :
    ∃ c : ℝ, c < 1 / 2 ∧ ∀ᶠ n : ℕ in atTop, (fm n : ℝ) ≤ 2 ^ (c * n) := by
  sorry

/-- Cameron and Erdős [CaEr90] proved that $f_m(n)>2^{n/4}$. -/
@[category research solved, AMS 5 11]
theorem erdos_877.variants.cameron_erdos :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) / 4) < fm n := by
  classical
  refine Filter.eventually_atTop.mpr ⟨24, fun n hn => ?_⟩
  let seed (m : ℕ) (s : Finset (Fin (m / 4))) : Finset ℕ :=
    insert m (Finset.univ.image fun i : Fin (m / 4) =>
      if i ∈ s then m - (2 * i.1 + 1) else 2 * i.1 + 1)
  have hseed : ∀ m, 4 ≤ m → m ≤ n → m % 2 = 0 → ∀ s : Finset (Fin (m / 4)),
      seed m s ⊆ Finset.Icc 1 n ∧ IsSumFree (seed m s : Set ℕ) := by
    intro m hm4 hmn hmev s
    refine ⟨fun x hx => ?_, isSumFree_iff.mpr fun a ha b hb hab => ?_⟩
    · simp only [seed, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨i, rfl⟩
      · exact Finset.mem_Icc.mpr ⟨by omega, hmn⟩
      · split_ifs <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · simp only [Finset.mem_coe, seed, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at ha hb hab
      have hodd : ∀ u, (∃ i : Fin (m / 4), (if i ∈ s then m - (2 * i.1 + 1) else 2 * i.1 + 1) = u)
          → u % 2 = 1 ∧ u < m := by
        rintro u ⟨i, rfl⟩; split_ifs <;> omega
      rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hab with h | hab
      · omega
      · obtain ⟨_, hlt⟩ := hodd _ hab; omega
      · obtain ⟨_, hlt⟩ := hodd _ hb; omega
      · obtain ⟨_, hlt⟩ := hodd _ hab; omega
      · obtain ⟨_, hlt⟩ := hodd _ ha; omega
      · obtain ⟨_, hlt⟩ := hodd _ hab; omega
      · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
        by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp only [hi, hj, ↓reduceIte] at h
        · omega
        · exact hj ((Fin.ext (by omega) : i = j) ▸ hi)
        · exact hi ((Fin.ext (by omega) : i = j) ▸ hj)
        · omega
      · obtain ⟨hoa, _⟩ := hodd _ ha; obtain ⟨hob, _⟩ := hodd _ hb
        obtain ⟨hoc, _⟩ := hodd _ hab; omega
  have hext : ∀ S ⊆ Finset.Icc 1 n, IsSumFree (S : Set ℕ) →
      ∃ A, IsMaximalSumFree n A ∧ S ⊆ A := fun S hS hSf => by
    let C := (Finset.Icc 1 n).powerset.filter fun B : Finset ℕ => IsSumFree (B : Set ℕ) ∧ S ⊆ B
    obtain ⟨A, hAC, hmax⟩ := C.exists_max_image Finset.card
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hSf, Finset.Subset.refl S⟩⟩
    obtain ⟨hAsub, hAf, hSA⟩ := Finset.mem_filter.mp hAC
    refine ⟨A, ⟨Finset.mem_powerset.mp hAsub, hAf, fun B hBn hBf hAB => ?_⟩, hSA⟩
    have hle := hmax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBn, hBf, hSA.trans hAB⟩)
    exact Finset.eq_of_subset_of_card_le hAB hle
  choose ext hext_max hext_sub using hext
  let m₀ := 2 * (n / 2)
  let m₁ := m₀ - 2
  let f₀ : Finset (Fin (m₀ / 4)) → Finset ℕ := fun s =>
    ext (seed m₀ s) (hseed m₀ (by omega) (by omega) (by omega) s).1
      (hseed m₀ (by omega) (by omega) (by omega) s).2
  let f₁ : Finset (Fin (m₁ / 4)) → Finset ℕ := fun s =>
    ext (seed m₁ s) (hseed m₁ (by omega) (by omega) (by omega) s).1
      (hseed m₁ (by omega) (by omega) (by omega) s).2
  have hinj : ∀ (m : ℕ) (hm4 : 4 ≤ m) (hmn : m ≤ n) (hmev : m % 2 = 0),
      Function.Injective fun s : Finset (Fin (m / 4)) =>
        ext (seed m s) (hseed m hm4 hmn hmev s).1 (hseed m hm4 hmn hmev s).2 := by
    intro m hm4 hmn hmev s₁ s₂ heq
    by_contra hne
    have hmem : ∀ s (i : Fin (m / 4)),
        (if i ∈ s then m - (2 * i.1 + 1) else 2 * i.1 + 1) ∈ seed m s := fun s i =>
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hs₁ := hseed m hm4 hmn hmev s₁
    have hs₂ := hseed m hm4 hmn hmev s₂
    let A := ext (seed m s₁) hs₁.1 hs₁.2
    have heq' : A = ext (seed m s₂) hs₂.1 hs₂.2 := heq
    have hsf := (hext_max _ hs₁.1 hs₁.2).2.1
    have hmA : m ∈ A := hext_sub _ hs₁.1 hs₁.2 (Finset.mem_insert_self m _)
    have hex : ∃ i : Fin (m / 4), (i ∈ s₁ ∧ i ∉ s₂) ∨ (i ∉ s₁ ∧ i ∈ s₂) := by
      by_contra h; push Not at h; exact hne (Finset.ext fun i =>
        ⟨(h i).1, fun hi => Classical.byContradiction fun h1 => (h i).2 h1 hi⟩)
    obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hex
    · have ha : m - (2 * i.1 + 1) ∈ A := hext_sub _ hs₁.1 hs₁.2 (by simpa [h1] using hmem s₁ i)
      have hb : 2 * i.1 + 1 ∈ A := by
        rw [heq']; exact hext_sub _ hs₂.1 hs₂.2 (by simpa [h2] using hmem s₂ i)
      exact isSumFree_iff.mp hsf _ ha _ hb (by
        have : m - (2 * i.1 + 1) + (2 * i.1 + 1) = m := by omega
        rwa [this])
    · have ha : 2 * i.1 + 1 ∈ A := hext_sub _ hs₁.1 hs₁.2 (by simpa [h1] using hmem s₁ i)
      have hb : m - (2 * i.1 + 1) ∈ A := by
        rw [heq']; exact hext_sub _ hs₂.1 hs₂.2 (by simpa [h2] using hmem s₂ i)
      exact isSumFree_iff.mp hsf _ ha _ hb (by
        have : 2 * i.1 + 1 + (m - (2 * i.1 + 1)) = m := by omega
        rwa [this])
  let up : Finset (Finset (Fin (m₁ / 4))) :=
    Finset.univ.image fun t : Fin (m₁ / 4 + 1) =>
      Finset.univ.filter fun j : Fin (m₁ / 4) => t.1 ≤ j.1
  let S₁ : Finset (Finset (Fin (m₁ / 4))) := Finset.univ \ up
  have hdisj : Disjoint (Finset.univ.image f₀) (S₁.image f₁) := by
    rw [Finset.disjoint_left]
    intro A hA₀ hA₁
    obtain ⟨s₀, -, rfl⟩ := Finset.mem_image.mp hA₀
    obtain ⟨s₁, hs₁, heq⟩ := Finset.mem_image.mp hA₁
    have hnotup : s₁ ∉ up := (Finset.mem_sdiff.mp hs₁).2
    have hgap : ∃ i : ℕ, ∃ h1 : i < m₁ / 4, ∃ h2 : i + 1 < m₁ / 4,
        ⟨i, h1⟩ ∈ s₁ ∧ ⟨i + 1, h2⟩ ∉ s₁ := by
      by_contra hno; push Not at hno
      apply hnotup; rw [Finset.mem_image]
      by_cases hne : s₁.Nonempty
      · let t := (s₁.image Fin.val).min' (hne.image Fin.val)
        have ht_mem : t ∈ s₁.image Fin.val := Finset.min'_mem (s₁.image Fin.val) (hne.image Fin.val)
        have ht_lt : t < m₁ / 4 := by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht_mem
          rw [← hj]; exact j.2
        refine ⟨⟨t, by omega⟩, Finset.mem_univ _, Finset.ext fun j => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hle
          have hbase : ⟨t, ht_lt⟩ ∈ s₁ := by
            obtain ⟨j₀, hj₀, hval⟩ := Finset.mem_image.mp ht_mem
            have : (⟨t, ht_lt⟩ : Fin (m₁ / 4)) = j₀ := Fin.ext hval.symm
            rwa [this]
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
          have hstep : ∀ k (hk : t + k < m₁ / 4), ⟨t + k, hk⟩ ∈ s₁ := fun k => by
            induction k with
            | zero => intro _; exact hbase
            | succ k ih => intro hk; exact hno (t + k) (by omega) hk (ih (by omega))
          have hj_eq : j = ⟨t + d, by omega⟩ := Fin.ext hd
          rw [hj_eq]; exact hstep d (by omega)
        · intro hj; exact Finset.min'_le (s₁.image Fin.val) j.1 (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨⟨m₁ / 4, by omega⟩, Finset.mem_univ _, Finset.ext fun j => ?_⟩
        simp [hne, Nat.not_le.mpr j.2]
    obtain ⟨i, h1, h2, hin, hout⟩ := hgap
    have hsf := (hext_max _ (hseed m₁ (by omega) (by omega) (by omega) s₁).1
      (hseed m₁ (by omega) (by omega) (by omega) s₁).2).2.1
    have ha : m₁ - (2 * i + 1) ∈ f₁ s₁ := hext_sub _ _ _ <|
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i, h1⟩, Finset.mem_univ _, by simp [hin]⟩)
    have hb : 2 * (i + 1) + 1 ∈ f₁ s₁ := hext_sub _ _ _ <|
      Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨i + 1, h2⟩, Finset.mem_univ _, by simp [hout]⟩)
    have hc : m₀ ∈ f₁ s₁ := heq.symm ▸ hext_sub _ _ _ (Finset.mem_insert_self m₀ _)
    exact isSumFree_iff.mp hsf _ ha _ hb (by
      have : m₁ - (2 * i + 1) + (2 * (i + 1) + 1) = m₀ := by omega
      rwa [this])
  have hfm_ge : 2 ^ (m₀ / 4) + (2 ^ (m₁ / 4) - (m₁ / 4 + 1)) ≤ fm n := by
    have hsub : Finset.univ.image f₀ ∪ S₁.image f₁ ⊆
        (Finset.Icc 1 n).powerset.filter (IsMaximalSumFree n) := by
      intro A hA
      rcases Finset.mem_union.mp hA with hA | hA
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hA
        have hm := hext_max _ (hseed m₀ (by omega) (by omega) (by omega) s).1
          (hseed m₀ (by omega) (by omega) (by omega) s).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hm.1, hm⟩
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hA
        have hm := hext_max _ (hseed m₁ (by omega) (by omega) (by omega) s).1
          (hseed m₁ (by omega) (by omega) (by omega) s).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hm.1, hm⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (hinj m₀ (by omega) (by omega) (by omega)),
      Finset.card_image_of_injective _ (hinj m₁ (by omega) (by omega) (by omega)),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hcard
    have hS₁ : 2 ^ (m₁ / 4) - (m₁ / 4 + 1) ≤ S₁.card := by
      have h1 : Finset.univ.card - up.card ≤ S₁.card := Finset.le_card_sdiff up Finset.univ
      have h2 : up.card ≤ m₁ / 4 + 1 := (Finset.card_image_le).trans (by simp)
      have h3 : (Finset.univ : Finset (Finset (Fin (m₁ / 4)))).card = 2 ^ (m₁ / 4) := by simp
      omega
    exact (Nat.add_le_add_left hS₁ _).trans hcard
  have hpow4 : (2 : ℕ) ^ n < (fm n) ^ 4 := by
    have hlin : ∀ t : ℕ, 5 ≤ t → t + 1 ≤ 2 ^ (t - 2) := fun t ht => by
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have : k + 1 - 2 = (k - 2) + 1 := by omega
        rw [this, pow_succ]; omega
    have h4 : (2 : ℕ) ^ (4 * (n / 4)) = (2 ^ (n / 4)) ^ 4 := by rw [← pow_mul, mul_comm]
    have hrem : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    have h1 : 4 * (fm n) ≥ if n % 4 ≤ 1 then 5 * 2 ^ (n / 4) else 7 * 2 ^ (n / 4) := by
      split_ifs with hr
      · have hq0 : m₀ / 4 = n / 4 := by omega
        have hq1 : m₁ / 4 = n / 4 - 1 := by omega
        rw [hq0, hq1] at hfm_ge
        have h2p : 2 ^ (n / 4) = 2 * 2 ^ (n / 4 - 1) := by
          conv_lhs => rw [show n / 4 = (n / 4 - 1) + 1 by omega, pow_succ, mul_comm]
        have h2p2 : 2 ^ (n / 4 - 1) = 2 * 2 ^ (n / 4 - 2) := by
          conv_lhs => rw [show n / 4 - 1 = (n / 4 - 2) + 1 by omega, pow_succ, mul_comm]
        have := hlin (n / 4) (by omega); omega
      · have hq0 : m₀ / 4 = n / 4 := by omega
        have hq1 : m₁ / 4 = n / 4 := by omega
        rw [hq0, hq1] at hfm_ge
        have h2p : 2 ^ (n / 4) = 4 * 2 ^ (n / 4 - 2) := by
          conv_lhs => rw [show n / 4 = (n / 4 - 2) + 2 by omega, pow_add]
          ring
        have := hlin (n / 4) (by omega); omega
    conv_lhs => rw [hrem, pow_add, h4]
    split_ifs at h1 with hr
    · have hmod : 2 ^ (n % 4) ≤ 2 := by
        have : n % 4 = 0 ∨ n % 4 = 1 := by omega
        rcases this with h | h <;> simp [h]
      have hpos : 0 < (2 ^ (n / 4)) ^ 4 := by positivity
      have hsq : 625 * (2 ^ (n / 4)) ^ 4 ≤ 256 * (fm n) ^ 4 := by
        have h := Nat.pow_le_pow_left h1 4
        rw [mul_pow, mul_pow] at h
        norm_num at h
        exact h
      have hmul : 256 * ((2 ^ (n / 4)) ^ 4 * 2 ^ (n % 4)) ≤ 512 * (2 ^ (n / 4)) ^ 4 := by
        calc 256 * ((2 ^ (n / 4)) ^ 4 * 2 ^ (n % 4))
            ≤ 256 * ((2 ^ (n / 4)) ^ 4 * 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmod)
          _ = 512 * (2 ^ (n / 4)) ^ 4 := by ring
      exact Nat.lt_of_mul_lt_mul_left (a := 256) (by omega)
    · have hmod : 2 ^ (n % 4) ≤ 8 := by
        have : n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases this with h | h <;> simp [h]
      have hpos : 0 < (2 ^ (n / 4)) ^ 4 := by positivity
      have hsq : 2401 * (2 ^ (n / 4)) ^ 4 ≤ 256 * (fm n) ^ 4 := by
        have h := Nat.pow_le_pow_left h1 4
        rw [mul_pow, mul_pow] at h
        norm_num at h
        exact h
      have hmul : 256 * ((2 ^ (n / 4)) ^ 4 * 2 ^ (n % 4)) ≤ 2048 * (2 ^ (n / 4)) ^ 4 := by
        calc 256 * ((2 ^ (n / 4)) ^ 4 * 2 ^ (n % 4))
            ≤ 256 * ((2 ^ (n / 4)) ^ 4 * 8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmod)
          _ = 2048 * (2 ^ (n / 4)) ^ 4 := by ring
      exact Nat.lt_of_mul_lt_mul_left (a := 256) (by omega)
  have hreal : ((2 : ℝ) ^ ((n : ℝ) / 4)) ^ 4 < ((fm n : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
    have hdiv : ((n : ℝ) / 4) * (4 : ℕ) = (n : ℝ) := by push_cast; ring
    rw [hdiv, Real.rpow_natCast]
    exact_mod_cast hpow4
  by_contra hle
  push Not at hle
  exact hreal.not_ge (pow_le_pow_left₀ (by positivity) hle 4)

/-- Balogh, Liu, Sharifzadeh, and Treglown [BLST15] proved that
$f_m(n)=2^{(\frac{1}{4}+o(1))n}$. -/
@[category research solved, AMS 5 11]
theorem erdos_877.variants.balogh_liu_sharifzadeh_treglown :
    Tendsto (fun n : ℕ ↦ logb 2 (fm n) / n) atTop (nhds (1 / 4)) := by
  sorry

end Erdos877
