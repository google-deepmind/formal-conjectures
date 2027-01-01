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
import Mathlib.NumberTheory.Chebyshev

/-!
# Erdős Problem 675

*References:*
- [erdosproblems.com/675](https://www.erdosproblems.com/675)
- [Er79] Erdős, Paul, *Some unconventional problems in number theory*. Math. Mag. (1979), 67-70.
- [Ho26] Ho, B. S., *A squarefree lower bound for Erdős Problem 675*.
  [PDF](https://boonsuan.github.io/erdos675_squarefree.pdf) (2026).
- [Li26] Liu, Y. L., *Erdős Problem #675, subquestion (a): a super-polynomial lower bound on
  local periods of the sums-of-two-squares set*. [PDF](https://leon2k2k2k.github.io/erdos675a.pdf) (2026).
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos675

/--
`IsTranslation A n t` says that $t \geq 1$ and, for all $1 \leq a \leq n$, $a \in A$ if and
only if $a + t \in A$.
-/
def IsTranslation (A : Set ℕ) (n t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → (a ∈ A ↔ a + t ∈ A)

/--
A set $A \subseteq \mathbb{N}$ has the translation property if, for every $n$, there is an
integer $t_n \geq 1$ such that, for all $1 \leq a \leq n$, $a \in A$ if and only if
$a + t_n \in A$.
-/
def HasTranslationProperty (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsTranslation A n t

/--
`minTranslation A n` is the least $t_n \geq 1$ such that, for all $1 \leq a \leq n$,
$a \in A$ if and only if $a + t_n \in A$. It is `0` if there is no such $t_n$.
-/
noncomputable def minTranslation (A : Set ℕ) (n : ℕ) : ℕ :=
  sInf {t : ℕ | IsTranslation A n t}

/-- `composedOf P` is the set of positive integers all of whose prime factors lie in `P`
(a version of `Nat.factoredNumbers` for an arbitrary set `P`). It contains $1$. -/
def composedOf (P : Set ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P}

/-- The set $\{1\}$ does not have the translation property: for $n = 1$ it would need
$1 + t \in \{1\}$ for some $t \geq 1$. -/
@[category test, AMS 11]
theorem not_hasTranslationProperty_singleton_one : ¬ HasTranslationProperty {1} := by
  intro h
  obtain ⟨t, ht1, ht⟩ := h 1
  have h1 : 1 + t ∈ ({1} : Set ℕ) := (ht 1 le_rfl le_rfl).mp (Set.mem_singleton 1)
  rw [Set.mem_singleton_iff] at h1
  omega

/-- The numbers $1, 2, 3$ are squarefree, and $t = 4$ is the least $t \geq 1$ such that
$1 + t$, $2 + t$ and $3 + t$ are all squarefree. -/
@[category test, AMS 11]
theorem minTranslation_squarefree_three : minTranslation {m : ℕ | Squarefree m} 3 = 4 := by
  refine IsLeast.csInf_eq ⟨⟨by norm_num, fun a ha1 ha3 ↦ ?_⟩, fun t ⟨ht1, ht⟩ ↦ ?_⟩
  · interval_cases a <;> simp [Nat.squarefree_iff_nodup_primeFactorsList]
  · by_contra! h
    have := ht (4 - t) (by omega) (by omega)
    interval_cases t <;> simp [Nat.squarefree_iff_nodup_primeFactorsList] at this

/-- If `P` contains every prime, then `composedOf P` is the set of all positive integers. -/
@[category test, AMS 11]
theorem composedOf_primes : composedOf {p : ℕ | p.Prime} = {m : ℕ | 0 < m} := by
  ext m
  show (0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ {p : ℕ | p.Prime}) ↔ 0 < m
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hp _ ↦ hp⟩⟩

/--
A set $A \subseteq \mathbb{N}$ has the translation property if, for every $n$, there is an
integer $t_n \geq 1$ such that, for all $1 \leq a \leq n$, $a \in A$ if and only if
$a + t_n \in A$. Does the set of sums of two squares $\{x^2 + y^2 : x, y \in \mathbb{N}\}$
have the translation property?
-/
@[category research open, question, AMS 11]
theorem erdos_675.parts.i :
    HasTranslationProperty {m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2} := by
  sorry

section Proof675PartII

open Finset Real
open scoped Nat.Prime

private lemma card_primes_Iic (n : ℕ) :
    ((Finset.Iic n).filter Nat.Prime).card = π n := by
  have h : Nat.primesLE n = (Finset.Iic n).filter Nat.Prime := by
    ext p; simp [Nat.mem_primesLE]
  rw [← h, Nat.primesLE_card_eq_primeCounting]

/-- Chebyshev's bounds in clean form `(1/4)(n/log n) ≤ π n ≤ 2(n/log n)` for large `n`. -/
private lemma exists_chebyshev_threshold :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (1 / 4 : ℝ) * ((n : ℝ) / Real.log n) ≤ (π n : ℝ) ∧
      (π n : ℝ) ≤ 2 * ((n : ℝ) / Real.log n) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h4 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
      have hcongr : (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) =ᶠ[atTop] fun n : ℕ ↦ 1 + 1 / (n : ℝ) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp
      rw [tendsto_congr' hcongr]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    have h5 := (h1.comp h2).mul h4
    rw [zero_mul] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1' : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [Function.comp]
    field_simp
  have hlow : ∀ᶠ n : ℕ in atTop, (1 / 4 : ℝ) * ((n : ℝ) / Real.log n) ≤ (π n : ℝ) := by
    filter_upwards [eventually_ge_atTop 10,
      hlog_div.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with n hn hln
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hln' : Real.log ((n : ℝ) + 1) < (1 / 4 : ℝ) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hln
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hge := Chebyshev.pi_ge n
    have hnum : (1 / 4 : ℝ) * (n : ℝ) ≤ (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by nlinarith
    calc (1 / 4 : ℝ) * ((n : ℝ) / Real.log n)
        = ((1 / 4 : ℝ) * (n : ℝ)) / Real.log n := by ring
      _ ≤ ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / Real.log n :=
          div_le_div_of_nonneg_right hnum hlog_pos.le
      _ ≤ (π n : ℝ) := by simpa using hge
  have hup : ∀ᶠ n : ℕ in atTop, (π n : ℝ) ≤ 2 * ((n : ℝ) / Real.log n) := by
    have hcheb : ∀ᶠ n : ℕ in atTop,
        (π ⌊(n : ℝ)⌋₊ : ℝ) ≤ (Real.log 4 + 1 / 2) * (n : ℝ) / Real.log (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually
        (Chebyshev.eventually_primeCounting_le (ε := (1 / 2 : ℝ)) (by norm_num))
    filter_upwards [hcheb, eventually_ge_atTop 10] with n hn hn10
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog4 : Real.log 4 < 3 / 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      have := Real.log_two_lt_d9
      linarith
    have hn' : (π n : ℝ) ≤ (Real.log 4 + 1 / 2) * (n : ℝ) / Real.log n := by simpa using hn
    calc (π n : ℝ) ≤ (Real.log 4 + 1 / 2) * (n : ℝ) / Real.log n := hn'
      _ ≤ 2 * (n : ℝ) / Real.log n := by gcongr; linarith
      _ = 2 * ((n : ℝ) / Real.log n) := by ring
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlow.and hup)
  exact ⟨max N₀ 100, le_max_right _ _, fun n hn ↦ hN₀ n ((le_max_left _ _).trans hn)⟩

/-- For a prime `q` not dividing `M`, at most `Y / q + 1` integers `m ∈ [1, Y]` satisfy
`q ∣ a + M * m`. -/
private lemma card_bad_mod_le {q M a Y : ℕ} (hq : q.Prime) (hMq : ¬ q ∣ M) :
    ((Finset.Icc 1 Y).filter (fun m ↦ q ∣ a + M * m)).card ≤ Y / q + 1 := by
  have hq_pos : 0 < q := hq.pos
  have haux : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → q ∣ a + M * m₁ → q ∣ a + M * m₂ →
      m₁ / q = m₂ / q → m₁ = m₂ := by
    intro m₁ m₂ hle h1 h2 hdiv
    have hsub : a + M * m₂ - (a + M * m₁) = M * (m₂ - m₁) := by rw [Nat.mul_sub]; omega
    have hdvd : q ∣ M * (m₂ - m₁) := hsub ▸ Nat.dvd_sub h2 h1
    have hqm : q ∣ m₂ - m₁ := (hq.dvd_mul.mp hdvd).resolve_left hMq
    have hlt : m₂ - m₁ < q := by
      have h1 := Nat.div_add_mod m₁ q; have h2 := Nat.div_add_mod m₂ q
      rw [hdiv] at h1
      have := Nat.mod_lt m₁ hq_pos; have := Nat.mod_lt m₂ hq_pos
      omega
    have := Nat.eq_zero_of_dvd_of_lt hqm hlt
    omega
  have hinj : Set.InjOn (fun m : ℕ ↦ m / q)
      (((Finset.Icc 1 Y).filter (fun m ↦ q ∣ a + M * m)) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hdiv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    dsimp only at hdiv
    rcases le_total m₁ m₂ with hle | hle
    · exact haux m₁ m₂ hle hm₁.2 hm₂.2 hdiv
    · exact (haux m₂ m₁ hle hm₂.2 hm₁.2 hdiv.symm).symm
  have hmaps : Set.MapsTo (fun m : ℕ ↦ m / q)
      (((Finset.Icc 1 Y).filter (fun m ↦ q ∣ a + M * m)) : Set ℕ)
      ((Finset.range (Y / q + 1)) : Set ℕ) := by
    intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2)
  calc ((Finset.Icc 1 Y).filter (fun m ↦ q ∣ a + M * m)).card
      ≤ (Finset.range (Y / q + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = Y / q + 1 := Finset.card_range _

/-- Product of any finite set of primes `≤ Z` is at most `4 ^ Z`. -/
private lemma prod_primes_le_four_pow {S : Finset ℕ} {Z : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ Z) :
    ∏ p ∈ S, p ≤ 4 ^ Z := by
  calc ∏ p ∈ S, p
      ≤ ∏ p ∈ (Finset.range (Z + 1)).filter Nat.Prime, p := by
        refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le (hS p hp).2, (hS p hp).1⟩
        · intro p hp _
          exact (Finset.mem_filter.mp hp).2.one_le
    _ = primorial Z := rfl
    _ ≤ 4 ^ Z := primorial_le_four_pow Z

/-- Rank-based alternating partition of a finite set of naturals. -/
private def altP (R : Finset ℕ) : Finset ℕ :=
  R.filter (fun p ↦ (R.filter (· < p)).card % 2 = 0)

private def altQ (R : Finset ℕ) : Finset ℕ :=
  R.filter (fun p ↦ (R.filter (· < p)).card % 2 = 1)

private lemma altP_union_altQ (R : Finset ℕ) : altP R ∪ altQ R = R := by
  ext p
  simp only [altP, altQ, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  · intro hp
    rcases Nat.mod_two_eq_zero_or_one (R.filter (· < p)).card with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩

private lemma disjoint_altP_altQ (R : Finset ℕ) : Disjoint (altP R) (altQ R) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [altP, altQ, Finset.mem_filter] at hp hq
  omega

private lemma card_range_mod_two (n : ℕ) :
    ((Finset.range n).filter (fun i ↦ i % 2 = 0)).card = (n + 1) / 2 ∧
    ((Finset.range n).filter (fun i ↦ i % 2 = 1)).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp only [h, ↓reduceIte, show ¬ (0 = 1) by decide,
        Finset.card_insert_of_notMem (by simp : n ∉ (Finset.range n).filter _)]
      omega
    · simp only [h, ↓reduceIte, show ¬ (1 = 0) by decide,
        Finset.card_insert_of_notMem (by simp : n ∉ (Finset.range n).filter _)]
      omega

/-- Rank map on any initial segment `R.filter (· ≤ x)` bijects with `Finset.range`. -/
private lemma alt_card_bounds (R : Finset ℕ) (x : ℕ) :
    2 * ((altP R).filter (· ≤ x)).card ≥ (R.filter (· ≤ x)).card ∧
    2 * ((altQ R).filter (· ≤ x)).card + 1 ≥ (R.filter (· ≤ x)).card := by
  set Rx := R.filter (· ≤ x)
  let e := Rx.orderEmbOfFin rfl
  have hmem_emb : ∀ q ∈ Rx, ∃ i : Fin Rx.card, e i = q := by
    intro q hq
    have : q ∈ (Rx : Set ℕ) := hq
    rw [← Finset.range_orderEmbOfFin Rx rfl] at this
    exact this
  have hrank : ∀ i : Fin Rx.card, (R.filter (· < e i)).card = i.val := by
    intro i
    have hfilt : R.filter (· < e i) = Rx.filter (· < e i) := by
      ext q
      simp only [Rx, Finset.mem_filter]
      have hei : e i ≤ x := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Rx rfl i)).2
      exact ⟨fun ⟨hq, hlt⟩ ↦ ⟨⟨hq, hlt.le.trans hei⟩, hlt⟩, fun ⟨⟨hq, _⟩, hlt⟩ ↦ ⟨hq, hlt⟩⟩
    rw [hfilt]
    have himg : Rx.filter (· < e i) = (Finset.univ.filter (fun j : Fin Rx.card ↦ j < i)).image e := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hq, hlt⟩
        obtain ⟨j, rfl⟩ := hmem_emb q hq
        exact ⟨j, e.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem Rx rfl j, e.lt_iff_lt.mpr hj⟩
    rw [himg, Finset.card_image_of_injective _ e.injective]
    have hbij : ((Finset.univ.filter (fun j : Fin Rx.card ↦ j < i)).image Fin.val) =
        Finset.range i.val := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hm ↦ ⟨⟨m, hm.trans i.isLt⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
  have hcount : ∀ r : ℕ, ((R.filter (fun p ↦ (R.filter (· < p)).card % 2 = r)).filter (· ≤ x)).card =
      ((Finset.range Rx.card).filter (fun i ↦ i % 2 = r)).card := by
    intro r
    refine Finset.card_bij (fun p _ ↦ (R.filter (· < p)).card) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      obtain ⟨i, rfl⟩ := hmem_emb p (Finset.mem_filter.mpr ⟨hp.1.1, hp.2⟩)
      rw [hrank i] at hp ⊢
      exact ⟨Finset.mem_range.mpr i.isLt, hp.1.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      obtain ⟨i₁, rfl⟩ := hmem_emb p₁ (Finset.mem_filter.mpr ⟨hp₁.1.1, hp₁.2⟩)
      obtain ⟨i₂, rfl⟩ := hmem_emb p₂ (Finset.mem_filter.mpr ⟨hp₂.1.1, hp₂.2⟩)
      rw [hrank i₁, hrank i₂] at heq
      exact congrArg e (Fin.ext heq)
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      let i : Fin Rx.card := ⟨m, hm.1⟩
      refine ⟨e i, ?_, hrank i⟩
      have hei := Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Rx rfl i)
      simp only [Finset.mem_filter, hrank i]
      exact ⟨⟨hei.1, hm.2⟩, hei.2⟩
  have hc := card_range_mod_two Rx.card
  rw [show ((altP R).filter (· ≤ x)).card = _ from hcount 0,
      show ((altQ R).filter (· ≤ x)).card = _ from hcount 1, hc.1, hc.2]
  omega

/-- Inductive stage state at index `k`. -/
private structure Stage (N₀ : ℕ) (k : ℕ) where
  X : ℕ
  P : Finset ℕ
  Q : Finset ℕ
  hX_ge : N₀ ≤ X
  hX_4000 : 4000 * (k + 1) ≤ X
  hX_log : 10000 * ((k + 1 : ℝ) ^ 2) < Real.log X
  hX_ratio : 3000 * (k + 1 : ℝ) ≤ (X : ℝ) / Real.log X
  hunion : P ∪ Q = (Finset.Iic X).filter Nat.Prime
  hdisj : Disjoint P Q
  hP_card : ((Finset.Iic X).filter Nat.Prime).card ≤ 3 * P.card
  hQ_card : ((Finset.Iic X).filter Nat.Prime).card ≤ 3 * Q.card

/-- Arbitrarily large `X` satisfies all growth conditions. -/
private lemma exists_large_X (N₀ M : ℕ) (k : ℕ)
    (hcheb : ∀ n : ℕ, N₀ ≤ n → (1 / 4 : ℝ) * ((n : ℝ) / Real.log n) ≤ (π n : ℝ)) :
    ∃ X : ℕ, M ≤ X ∧ N₀ ≤ X ∧ 4000 * (k + 1) ≤ X ∧
      10000 * ((k + 1 : ℝ) ^ 2) < Real.log X ∧
      3000 * (k + 1 : ℝ) ≤ (X : ℝ) / Real.log X ∧
      10 * π M ≤ π X := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
      have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        exact div_pos (Real.log_pos hx) (by linarith)
      have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos)
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
      simp [inv_div]
    exact h1.comp tendsto_natCast_atTop_atTop
  have hpi : ∀ᶠ n : ℕ in atTop, 10 * π M ≤ π n := by
    filter_upwards [eventually_ge_atTop N₀,
      hdiv.eventually (eventually_ge_atTop (40 * (π M : ℝ)))] with n hn hdn
    have h1 := hcheb n hn
    have h2 : (10 * π M : ℝ) ≤ (π n : ℝ) := by linarith
    exact_mod_cast h2
  have hall := (eventually_ge_atTop M).and <| (eventually_ge_atTop N₀).and <|
    (eventually_ge_atTop (4000 * (k + 1))).and <|
    (hlog.eventually (eventually_gt_atTop (10000 * ((k + 1 : ℝ) ^ 2)))).and <|
    (hdiv.eventually (eventually_ge_atTop (3000 * (k + 1 : ℝ)))).and hpi
  obtain ⟨X, h1, h2, h3, h4, h5, h6⟩ := hall.exists
  exact ⟨X, h1, h2, h3, h4, h5, h6⟩

/-- Base stage `k = 0`. -/
private noncomputable def initStage (N₀ : ℕ) (_hN₀ : 100 ≤ N₀)
    (hcheb : ∀ n : ℕ, N₀ ≤ n → (1 / 4 : ℝ) * ((n : ℝ) / Real.log n) ≤ (π n : ℝ)) :
    Stage N₀ 0 := by
  have hex := exists_large_X N₀ N₀ 0 hcheb
  set X := Classical.choose hex
  have hX : N₀ ≤ X ∧ N₀ ≤ X ∧ 4000 * (0 + 1) ≤ X ∧
      10000 * (((0 : ℕ) : ℝ) + 1) ^ 2 < Real.log X ∧
      3000 * (((0 : ℕ) : ℝ) + 1) ≤ (X : ℝ) / Real.log X ∧
      10 * π N₀ ≤ π X := Classical.choose_spec hex
  set R := (Finset.Iic X).filter Nat.Prime
  have hR_card : 100 ≤ R.card := by
    have h1 := hcheb X hX.2.1
    rw [show R.card = π X from card_primes_Iic X]
    have h2 : (3000 : ℝ) ≤ (X : ℝ) / Real.log X := by linarith [hX.2.2.2.2.1]
    have h3 : (100 : ℝ) ≤ (π X : ℝ) := by linarith
    exact_mod_cast h3
  have hb := alt_card_bounds R X
  have hRx : R.filter (· ≤ X) = R :=
    Finset.filter_true_of_mem fun p hp ↦ Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1
  have hPx : (altP R).filter (· ≤ X) = altP R :=
    Finset.filter_true_of_mem fun p hp ↦
      Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hQx : (altQ R).filter (· ≤ X) = altQ R :=
    Finset.filter_true_of_mem fun p hp ↦
      Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  rw [hRx, hPx, hQx] at hb
  exact
    { X := X
      P := altP R
      Q := altQ R
      hX_ge := hX.2.1
      hX_4000 := hX.2.2.1
      hX_log := hX.2.2.2.1
      hX_ratio := hX.2.2.2.2.1
      hunion := altP_union_altQ R
      hdisj := disjoint_altP_altQ R
      hP_card := by change R.card ≤ 3 * (altP R).card; omega
      hQ_card := by change R.card ≤ 3 * (altQ R).card; omega }

/-- Helper 1 for the inductive step: pick `m ∈ [1, s.X]` so `t = M * m` avoids all `q ∈ Q_hi`
for every `a ∈ [1, k + 1]`. -/
private lemma exists_good_shift {N₀ k : ℕ} (hN₀ : 100 ≤ N₀)
    (s : Stage N₀ k)
    (hpi_up : (π (s.X) : ℝ) ≤ 2 * ((s.X : ℝ) / Real.log s.X)) :
    let n := k + 1
    let Z := s.X / (2000 * n)
    let Q_lo := s.Q.filter (· ≤ Z)
    let Q_hi := s.Q.filter (Z < ·)
    let M := ∏ q ∈ Q_lo, q
    ∃ m ∈ Finset.Icc 1 s.X, ∀ a ∈ Finset.Icc 1 n, ∀ q ∈ Q_hi, ¬ q ∣ a + M * m := by
  intro n Z Q_lo Q_hi M
  have hQ_sub : ∀ q ∈ s.Q, q.Prime ∧ q ≤ s.X := fun q hq ↦ by
    have hmem : q ∈ (Finset.Iic s.X).filter Nat.Prime := s.hunion ▸ Finset.mem_union_right _ hq
    exact ⟨(Finset.mem_filter.mp hmem).2, Finset.mem_Iic.mp (Finset.mem_filter.mp hmem).1⟩
  have hZ_ge : 2 ≤ Z :=
    (Nat.le_div_iff_mul_le (by dsimp only [n]; omega)).mpr (by have := s.hX_4000; dsimp only [n]; linarith)
  set bad := (Finset.Icc 1 n).biUnion fun a ↦
    Q_hi.biUnion fun q ↦ (Finset.Icc 1 s.X).filter fun m ↦ q ∣ a + M * m
  have hbad_lt : bad.card < s.X := by
    have hstep1 : bad.card ≤ ∑ a ∈ Finset.Icc 1 n,
        ∑ q ∈ Q_hi, ((Finset.Icc 1 s.X).filter fun m ↦ q ∣ a + M * m).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
    have hinner : ∀ a ∈ Finset.Icc 1 n, ∀ q ∈ Q_hi,
        ((Finset.Icc 1 s.X).filter fun m ↦ q ∣ a + M * m).card ≤ 4000 * n + 1 := by
      intro a _ q hq
      have hq' := Finset.mem_filter.mp hq
      have hqp : q.Prime := (hQ_sub q hq'.1).1
      have hMq : ¬ q ∣ M := by
        intro hdvd
        obtain ⟨r, hr, hqr⟩ := hqp.prime.dvd_finsetProd_iff _ |>.mp hdvd
        have hr' := Finset.mem_filter.mp hr
        have hreq : q = r := (Nat.prime_dvd_prime_iff_eq hqp (hQ_sub r hr'.1).1).mp hqr
        have : Z < q := hq'.2; have : r ≤ Z := hr'.2; omega
      have hle := card_bad_mod_le (Y := s.X) (a := a) hqp hMq
      have hdiv_le : s.X / q ≤ 4000 * n := by
        have h1 : s.X / q ≤ s.X / Z := Nat.div_le_div_left (le_of_lt hq'.2) (by omega)
        have hrem : s.X < 2000 * n * (Z + 1) := by
          have := Nat.lt_div_mul_add (a := s.X) (b := 2000 * n) (by dsimp [n]; omega)
          dsimp [Z]; nlinarith
        have h2 : s.X / Z ≤ 4000 * n :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith))
        omega
      omega
    have hQhi_le : Q_hi.card ≤ π s.X := by
      rw [← card_primes_Iic]
      exact Finset.card_le_card fun q hq ↦ by
        have := hQ_sub q (Finset.mem_filter.mp hq).1; simp [this.1, this.2]
    have hbad_nat : bad.card ≤ n * π s.X * (4000 * n + 1) := by
      calc bad.card
          ≤ ∑ a ∈ Finset.Icc 1 n, ∑ _q ∈ Q_hi, (4000 * n + 1) :=
            hstep1.trans (Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun q hq ↦ hinner a ha q hq)
        _ = n * (Q_hi.card * (4000 * n + 1)) := by simp
        _ ≤ n * (π s.X * (4000 * n + 1)) := by gcongr
        _ = n * π s.X * (4000 * n + 1) := by ring
    have hlog_pos : 0 < Real.log (s.X : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < s.X by have := s.hX_ge; omega))
    have hbad_real : (bad.card : ℝ) < (s.X : ℝ) := by
      have h1 : (bad.card : ℝ) ≤ (n : ℝ) * (π s.X : ℝ) * (4000 * (n : ℝ) + 1) := by
        exact_mod_cast hbad_nat
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos k
      have hlog : 10000 * ((n : ℝ) ^ 2) < Real.log s.X := by
        simpa [n, Nat.cast_add, Nat.cast_one] using s.hX_log
      have hX_pos : (0 : ℝ) < s.X := by
        exact_mod_cast (show 0 < s.X by have := s.hX_ge; omega)
      have hnum : (n : ℝ) * (2 * (s.X : ℝ)) * (4000 * (n : ℝ) + 1) < (s.X : ℝ) * Real.log s.X := by
        have : 2 * (n : ℝ) * (4000 * (n : ℝ) + 1) < Real.log s.X := by nlinarith
        nlinarith
      calc (bad.card : ℝ)
          ≤ (n : ℝ) * (π s.X : ℝ) * (4000 * (n : ℝ) + 1) := h1
        _ ≤ (n : ℝ) * (2 * ((s.X : ℝ) / Real.log s.X)) * (4000 * (n : ℝ) + 1) := by gcongr
        _ = ((n : ℝ) * (2 * (s.X : ℝ)) * (4000 * (n : ℝ) + 1)) / Real.log s.X := by ring
        _ < ((s.X : ℝ) * Real.log s.X) / Real.log s.X := div_lt_div_of_pos_right hnum hlog_pos
        _ = (s.X : ℝ) := mul_div_cancel_right₀ _ hlog_pos.ne'
    exact_mod_cast hbad_real
  have hdiff : ((Finset.Icc 1 s.X) \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    simp at hle; omega
  obtain ⟨m, hm⟩ := hdiff
  rw [Finset.mem_sdiff] at hm
  refine ⟨m, hm.1, fun a ha q hq hdvd ↦ hm.2 ?_⟩
  exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hm.1, hdvd⟩⟩⟩

/-- Helper 2 for the inductive step: bound the number of new primes `> s.X` dividing `a + t`. -/
private lemma card_bad_primes_le {N₀ k t : ℕ} (hN₀ : 100 ≤ N₀)
    (s : Stage N₀ k)
    (hpi_low : (1 / 4 : ℝ) * ((s.X : ℝ) / Real.log s.X) ≤ (π s.X : ℝ))
    (ht_le : t ≤ 4 ^ (s.X / (2000 * (k + 1))) * s.X) :
    let B := (Finset.Icc 1 (k + 1)).biUnion fun a ↦ (a + t).primeFactors.filter (s.X < ·)
    100 * (B.card + 1) ≤ π s.X := by
  intro B
  set n := k + 1
  set Z := s.X / (2000 * n)
  have hX_ge : 100 ≤ s.X := hN₀.trans s.hX_ge
  have hlog_pos : 0 < Real.log (s.X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < s.X by omega))
  have hSa : ∀ a ∈ Finset.Icc 1 n,
      (((a + t).primeFactors.filter (s.X < ·)).card : ℝ) * Real.log s.X ≤
        2 * Real.log s.X + (s.X : ℝ) / (1000 * n) := by
    intro a ha
    set Sa := (a + t).primeFactors.filter (s.X < ·)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have han : a ≤ n := (Finset.mem_Icc.mp ha).2
    have hpow_le : s.X ^ Sa.card ≤ a + t := by
      calc s.X ^ Sa.card
          = ∏ _p ∈ Sa, s.X := by simp
        _ ≤ ∏ p ∈ Sa, p := Finset.prod_le_prod' fun p hp ↦ le_of_lt (Finset.mem_filter.mp hp).2
        _ ≤ ∏ p ∈ (a + t).primeFactors, p :=
            Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) fun p hp _ ↦
              (Nat.prime_of_mem_primeFactors hp).one_le
        _ ≤ a + t := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (a + t))
    have hat_le : a + t ≤ 2 * (4 ^ Z * s.X) := by
      have h1 : a ≤ s.X := by have := s.hX_4000; omega
      have h2 : 1 ≤ 4 ^ Z := Nat.one_le_pow Z 4 (by norm_num)
      have h3 : a ≤ 4 ^ Z * s.X := le_trans h1 (Nat.le_mul_of_pos_left s.X (by omega))
      omega
    have hpow_real : ((s.X : ℝ) ^ Sa.card) ≤ 2 * ((4 : ℝ) ^ Z * (s.X : ℝ)) := by
      exact_mod_cast hpow_le.trans hat_le
    have hlog_ineq : Real.log ((s.X : ℝ) ^ Sa.card) ≤ Real.log (2 * ((4 : ℝ) ^ Z * (s.X : ℝ))) :=
      Real.log_le_log (by positivity) hpow_real
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_ineq
    have hlog2_le : Real.log 2 ≤ Real.log (s.X : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ s.X by omega))
    have hlog4_le : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; push_cast; have := Real.log_two_lt_d9; linarith
    have hZ_real : (Z : ℝ) ≤ (s.X : ℝ) / (2000 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self s.X (2000 * n)
    calc (Sa.card : ℝ) * Real.log s.X
        ≤ Real.log 2 + (Z : ℝ) * Real.log 4 + Real.log s.X := by linarith
      _ ≤ Real.log s.X + ((s.X : ℝ) / (2000 * (n : ℝ))) * 2 + Real.log s.X := by gcongr
      _ = 2 * Real.log s.X + (s.X : ℝ) / (1000 * n) := by ring
  have hB_sum : (B.card : ℝ) * Real.log s.X ≤
      2 * (n : ℝ) * Real.log s.X + (s.X : ℝ) / 1000 := by
    have hcard_le : (B.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 n,
        (((a + t).primeFactors.filter (s.X < ·)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (B.card : ℝ) * Real.log s.X
        ≤ (∑ a ∈ Finset.Icc 1 n, (((a + t).primeFactors.filter (s.X < ·)).card : ℝ)) *
            Real.log s.X := by gcongr
      _ = ∑ a ∈ Finset.Icc 1 n,
            (((a + t).primeFactors.filter (s.X < ·)).card : ℝ) * Real.log s.X :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _a ∈ Finset.Icc 1 n, (2 * Real.log s.X + (s.X : ℝ) / (1000 * n)) :=
          Finset.sum_le_sum hSa
      _ = (n : ℝ) * (2 * Real.log s.X + (s.X : ℝ) / (1000 * n)) := by simp; ring
      _ = 2 * (n : ℝ) * Real.log s.X + (s.X : ℝ) / 1000 := by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp
  have hB_div : (B.card : ℝ) ≤ 2 * (n : ℝ) + (1 / 1000 : ℝ) * ((s.X : ℝ) / Real.log s.X) := by
    have h1 : (2 * (n : ℝ) + (1 / 1000 : ℝ) * ((s.X : ℝ) / Real.log s.X)) * Real.log s.X =
        2 * (n : ℝ) * Real.log s.X + (s.X : ℝ) / 1000 := by
      field_simp
    exact le_of_mul_le_mul_right (hB_sum.trans_eq h1.symm) hlog_pos
  have hratio : 3000 * (n : ℝ) ≤ (s.X : ℝ) / Real.log s.X := by
    simpa [n, Nat.cast_add, Nat.cast_one] using s.hX_ratio
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos k
  have hfinal : 100 * ((B.card : ℝ) + 1) ≤ (π s.X : ℝ) := by linarith
  exact_mod_cast hfinal

/-- Bundled step record for recursion. -/
private structure StepData (N₀ : ℕ) (k : ℕ) (s : Stage N₀ k) where
  next : Stage N₀ (k + 1)
  t : ℕ
  hX_lt : s.X < next.X
  hP_eq : s.P = next.P.filter (· ≤ s.X)
  hQ_eq : s.Q = next.Q.filter (· ≤ s.X)
  ht1 : 1 ≤ t
  hnt_le : k + 1 + t ≤ next.X
  htrans : ∀ a ∈ Finset.Icc 1 (k + 1),
    (∃ q ∈ next.Q, q ∣ a) ↔ (∃ q ∈ next.Q, q ∣ a + t)
  hdens : ∀ x : ℕ, s.X < x → x ≤ next.X →
    ((Finset.Iic x).filter Nat.Prime).card ≤ 4 * (next.P.filter (· ≤ x)).card ∧
    ((Finset.Iic x).filter Nat.Prime).card ≤ 4 * (next.Q.filter (· ≤ x)).card

/-- One inductive step: given `Stage N₀ k`, produce `StepData N₀ k s`. -/
private noncomputable def makeStep (N₀ : ℕ) (hN₀ : 100 ≤ N₀)
    (hcheb : ∀ n : ℕ, N₀ ≤ n →
      (1 / 4 : ℝ) * ((n : ℝ) / Real.log n) ≤ (π n : ℝ) ∧
      (π n : ℝ) ≤ 2 * ((n : ℝ) / Real.log n))
    {k : ℕ} (s : Stage N₀ k) : StepData N₀ k s := by
  set n := k + 1
  set Z := s.X / (2000 * n)
  have hX_ge : 100 ≤ s.X := hN₀.trans s.hX_ge
  have hlog_pos : 0 < Real.log (s.X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < s.X by omega))
  have hn_lt_Z : n < Z := by
    have h1 : 10000 * ((n : ℝ) ^ 2) < Real.log s.X := by
      simpa [n, Nat.cast_add, Nat.cast_one] using s.hX_log
    have h2 : 3000 * (n : ℝ) ≤ (s.X : ℝ) / Real.log s.X := by
      simpa [n, Nat.cast_add, Nat.cast_one] using s.hX_ratio
    have h3 : 3000 * (n : ℝ) * Real.log s.X ≤ (s.X : ℝ) := (le_div_iff₀ hlog_pos).mp h2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos k
    have h4 : (2000 * n * (n + 1) : ℝ) < (s.X : ℝ) := by nlinarith
    have h5 : 2000 * n * (n + 1) < s.X := by exact_mod_cast h4
    have h6 : n + 1 ≤ Z :=
      (Nat.le_div_iff_mul_le (by dsimp [n]; omega)).mpr (by nlinarith)
    omega
  have hQ_sub : ∀ q ∈ s.Q, q.Prime ∧ q ≤ s.X := fun q hq ↦ by
    have hmem : q ∈ (Finset.Iic s.X).filter Nat.Prime := s.hunion ▸ Finset.mem_union_right _ hq
    exact ⟨(Finset.mem_filter.mp hmem).2, Finset.mem_Iic.mp (Finset.mem_filter.mp hmem).1⟩
  have hP_le : ∀ p ∈ s.P, p ≤ s.X := fun p hp ↦
    Finset.mem_Iic.mp (Finset.mem_filter.mp (s.hunion ▸ Finset.mem_union_left _ hp)).1
  set Q_lo := s.Q.filter (· ≤ Z)
  set Q_hi := s.Q.filter (Z < ·)
  set M := ∏ q ∈ Q_lo, q
  have hM_pos : 0 < M := Finset.prod_pos fun q hq ↦ (hQ_sub q (Finset.mem_filter.mp hq).1).1.pos
  have hM_le : M ≤ 4 ^ Z := prod_primes_le_four_pow fun q hq ↦ by
    have hq' := Finset.mem_filter.mp hq; exact ⟨(hQ_sub q hq'.1).1, hq'.2⟩
  have hshift := exists_good_shift hN₀ s (hcheb s.X s.hX_ge).2
  set m := Classical.choose hshift
  have hm_spec : m ∈ Finset.Icc 1 s.X ∧ ∀ a ∈ Finset.Icc 1 n, ∀ q ∈ Q_hi, ¬ q ∣ a + M * m :=
    Classical.choose_spec hshift
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_spec.1).1
  have hmX : m ≤ s.X := (Finset.mem_Icc.mp hm_spec.1).2
  set t := M * m
  have ht1 : 1 ≤ t := Nat.mul_pos hM_pos (by omega)
  have ht_le : t ≤ 4 ^ Z * s.X := Nat.mul_le_mul hM_le hmX
  set B := (Finset.Icc 1 n).biUnion fun a ↦ (a + t).primeFactors.filter (s.X < ·)
  have hB_prime : ∀ p ∈ B, p.Prime ∧ s.X < p ∧ p ≤ n + t := by
    intro p hp
    obtain ⟨a, ha, hp'⟩ := Finset.mem_biUnion.mp hp
    have hp'' := Finset.mem_filter.mp hp'
    have hmem := Nat.mem_primeFactors.mp hp''.1
    have ha' := Finset.mem_Icc.mp ha
    exact ⟨hmem.1, hp''.2, (Nat.le_of_dvd (by omega) hmem.2.1).trans (by omega)⟩
  have hB_bound : 100 * (B.card + 1) ≤ π s.X :=
    card_bad_primes_le hN₀ s (hcheb s.X s.hX_ge).1 ht_le
  set M_req := max (n + t) s.X + 1
  have hexX' := exists_large_X N₀ M_req (k + 1) (fun x hx ↦ (hcheb x hx).1)
  set X' := Classical.choose hexX'
  have hX'_spec : M_req ≤ X' ∧ N₀ ≤ X' ∧ 4000 * (k + 1 + 1) ≤ X' ∧
      10000 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 < Real.log X' ∧
      3000 * (((k + 1 : ℕ) : ℝ) + 1) ≤ (X' : ℝ) / Real.log X' ∧
      10 * π M_req ≤ π X' := Classical.choose_spec hexX'
  have hX_lt : s.X < X' := by omega
  have hnt_le : n + t ≤ X' := by omega
  have hpi_10 : 10 * π s.X ≤ π X' :=
    (Nat.mul_le_mul_left 10 (Nat.monotone_primeCounting (by omega : s.X ≤ M_req))).trans
      hX'_spec.2.2.2.2.2
  set I := (Finset.Ioc s.X X').filter Nat.Prime
  have hB_sub_I : B ⊆ I := fun p hp ↦ by
    have := hB_prime p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨this.2.1, this.2.2.trans hnt_le⟩, this.1⟩
  have hI_gt : ∀ p ∈ I, s.X < p := fun p hp ↦ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  set R := I \ B
  set P' := s.P ∪ B ∪ altP R
  set Q' := s.Q ∪ altQ R
  have hP'_filter : P'.filter (· ≤ s.X) = s.P := by
    ext p; simp only [P', Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨(hp | hp) | hp, hle⟩
      · exact hp
      · exfalso; have := (hB_prime p hp).2.1; omega
      · exfalso; have := hI_gt p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1; omega
    · intro hp; exact ⟨Or.inl (Or.inl hp), hP_le p hp⟩
  have hQ'_filter : Q'.filter (· ≤ s.X) = s.Q := by
    ext p; simp only [Q', Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp | hp, hle⟩
      · exact hp
      · exfalso; have := hI_gt p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1; omega
    · intro hp; exact ⟨Or.inl hp, (hQ_sub p hp).2⟩
  have hunion' : P' ∪ Q' = (Finset.Iic X').filter Nat.Prime := by
    ext p; simp only [P', Q', Finset.mem_union, Finset.mem_filter, Finset.mem_Iic]
    constructor
    · rintro (((hp | hp) | hp) | (hp | hp))
      · have h := s.hunion ▸ Finset.mem_union_left _ hp
        simp only [Finset.mem_filter, Finset.mem_Iic] at h; exact ⟨h.1.trans hX_lt.le, h.2⟩
      · have := hB_prime p hp; exact ⟨this.2.2.trans hnt_le, this.1⟩
      · have hpI := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
        simp only [I, Finset.mem_filter, Finset.mem_Ioc] at hpI; exact ⟨hpI.1.2, hpI.2⟩
      · have := hQ_sub p hp; exact ⟨this.2.trans hX_lt.le, this.1⟩
      · have hpI := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
        simp only [I, Finset.mem_filter, Finset.mem_Ioc] at hpI; exact ⟨hpI.1.2, hpI.2⟩
    · rintro ⟨hle, hp⟩
      rcases le_or_gt p s.X with h | h
      · rcases Finset.mem_union.mp (by rw [s.hunion]; simp [h, hp] : p ∈ s.P ∪ s.Q) with h1 | h2
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inr (Or.inl h2)
      · have hpI : p ∈ I := by simp [I, h, hle, hp]
        by_cases hpB : p ∈ B
        · exact Or.inl (Or.inl (Or.inr hpB))
        · have hpR : p ∈ altP R ∪ altQ R := by
            rw [altP_union_altQ]; exact Finset.mem_sdiff.mpr ⟨hpI, hpB⟩
          rcases Finset.mem_union.mp hpR with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h2)
  have hdisj' : Disjoint P' Q' := by
    rw [Finset.disjoint_left]; intro p hpP hpQ
    simp only [P', Q', Finset.mem_union] at hpP hpQ
    rcases hpP with (hp | hp) | hp <;> rcases hpQ with hq | hq
    · exact Finset.disjoint_left.mp s.hdisj hp hq
    · have := hP_le p hp; have := hI_gt p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1; omega
    · have := (hB_prime p hp).2.1; have := (hQ_sub p hq).2; omega
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2 hp
    · have := hI_gt p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1; have := (hQ_sub p hq).2; omega
    · exact Finset.disjoint_left.mp (disjoint_altP_altQ R) hp hq
  have hsplit : ∀ x : ℕ, s.X < x → x ≤ X' →
      2 * ((P'.filter (· ≤ x)).card - s.P.card) ≥
        ((Finset.Iic x).filter Nat.Prime).card - ((Finset.Iic s.X).filter Nat.Prime).card ∧
      2 * ((Q'.filter (· ≤ x)).card - s.Q.card) + B.card + 1 ≥
        ((Finset.Iic x).filter Nat.Prime).card - ((Finset.Iic s.X).filter Nat.Prime).card ∧
      s.P.card ≤ (P'.filter (· ≤ x)).card ∧
      s.Q.card ≤ (Q'.filter (· ≤ x)).card := by
    intro x hx1 hx2
    have hPsub : s.P ⊆ P'.filter (· ≤ x) := fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hp), (hP_le p hp).trans hx1.le⟩
    have hQsub : s.Q ⊆ Q'.filter (· ≤ x) := fun p hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp, (hQ_sub p hp).2.trans hx1.le⟩
    have hIx_eq : (I.filter (· ≤ x)).card =
        ((Finset.Iic x).filter Nat.Prime).card - ((Finset.Iic s.X).filter Nat.Prime).card := by
      have hd : Disjoint ((Finset.Iic s.X).filter Nat.Prime) (I.filter (· ≤ x)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := Finset.mem_Iic.mp (Finset.mem_filter.mp h1).1
        have := hI_gt p (Finset.mem_filter.mp h2).1; omega
      have hu : ((Finset.Iic s.X).filter Nat.Prime) ∪ (I.filter (· ≤ x)) =
          (Finset.Iic x).filter Nat.Prime := by
        ext p
        simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
        constructor
        · rintro (⟨h1, hp⟩ | ⟨⟨⟨_, _⟩, hp⟩, h2⟩)
          · exact ⟨h1.trans hx1.le, hp⟩
          · exact ⟨h2, hp⟩
        · rintro ⟨hpx, hp⟩
          rcases le_or_gt p s.X with h | h
          · exact Or.inl ⟨h, hp⟩
          · exact Or.inr ⟨⟨⟨h, hpx.trans hx2⟩, hp⟩, hpx⟩
      have hc := Finset.card_union_of_disjoint hd; rw [hu] at hc; omega
    have hIx_split : (I.filter (· ≤ x)).card = (B.filter (· ≤ x)).card + (R.filter (· ≤ x)).card := by
      have hd : Disjoint (B.filter (· ≤ x)) (R.filter (· ≤ x)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      have hu : (B.filter (· ≤ x)) ∪ (R.filter (· ≤ x)) = I.filter (· ≤ x) := by
        ext p; simp only [R, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro (⟨hB, hx⟩ | ⟨⟨hI, _⟩, hx⟩)
          · exact ⟨hB_sub_I hB, hx⟩
          · exact ⟨hI, hx⟩
        · rintro ⟨hI, hx⟩
          by_cases hB : p ∈ B
          · exact Or.inl ⟨hB, hx⟩
          · exact Or.inr ⟨⟨hI, hB⟩, hx⟩
      rw [← hu, Finset.card_union_of_disjoint hd]
    have hP'_card_eq : (P'.filter (· ≤ x)).card =
        s.P.card + (B.filter (· ≤ x)).card + ((altP R).filter (· ≤ x)).card := by
      have hu : P'.filter (· ≤ x) = s.P ∪ (B.filter (· ≤ x)) ∪ ((altP R).filter (· ≤ x)) := by
        ext p; simp only [P', Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨(hp | hp) | hp, hx⟩
          · exact Or.inl (Or.inl hp)
          · exact Or.inl (Or.inr ⟨hp, hx⟩)
          · exact Or.inr ⟨hp, hx⟩
        · rintro ((hp | ⟨hp, hx⟩) | ⟨hp, hx⟩)
          · exact ⟨Or.inl (Or.inl hp), (hP_le p hp).trans hx1.le⟩
          · exact ⟨Or.inl (Or.inr hp), hx⟩
          · exact ⟨Or.inr hp, hx⟩
      have hd1 : Disjoint s.P (B.filter (· ≤ x)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := hP_le p h1; have := (hB_prime p (Finset.mem_filter.mp h2).1).2.1; omega
      have hd2 : Disjoint (s.P ∪ B.filter (· ≤ x)) ((altP R).filter (· ≤ x)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have hpR := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
        rcases Finset.mem_union.mp h1 with hp | hp
        · have := hP_le p hp; have := hI_gt p (Finset.mem_sdiff.mp hpR).1; omega
        · exact (Finset.mem_sdiff.mp hpR).2 (Finset.mem_filter.mp hp).1
      rw [hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hQ'_card_eq : (Q'.filter (· ≤ x)).card = s.Q.card + ((altQ R).filter (· ≤ x)).card := by
      have hu : Q'.filter (· ≤ x) = s.Q ∪ ((altQ R).filter (· ≤ x)) := by
        ext p; simp only [Q', Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨h, hx⟩ ↦ h.elim Or.inl (fun hq ↦ Or.inr ⟨hq, hx⟩),
          fun h ↦ h.elim (fun hq ↦ ⟨Or.inl hq, (hQ_sub p hq).2.trans hx1.le⟩)
            (fun ⟨hq, hx⟩ ↦ ⟨Or.inr hq, hx⟩)⟩
      have hd : Disjoint s.Q ((altQ R).filter (· ≤ x)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have hpR := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
        have := (hQ_sub p h1).2; have := hI_gt p (Finset.mem_sdiff.mp hpR).1; omega
      rw [hu, Finset.card_union_of_disjoint hd]
    have halt := alt_card_bounds R x
    have hBx_le : (B.filter (· ≤ x)).card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    refine ⟨?_, ?_, Finset.card_le_card hPsub, Finset.card_le_card hQsub⟩ <;> omega
  have hX'_split := hsplit X' hX_lt le_rfl
  have hP'_X' : P'.filter (· ≤ X') = P' :=
    Finset.filter_true_of_mem fun p hp ↦
      Finset.mem_Iic.mp (Finset.mem_filter.mp (hunion' ▸ Finset.mem_union_left _ hp)).1
  have hQ'_X' : Q'.filter (· ≤ X') = Q' :=
    Finset.filter_true_of_mem fun p hp ↦
      Finset.mem_Iic.mp (Finset.mem_filter.mp (hunion' ▸ Finset.mem_union_right _ hp)).1
  rw [hP'_X', hQ'_X'] at hX'_split
  have hP'_card3 : ((Finset.Iic X').filter Nat.Prime).card ≤ 3 * P'.card := by
    have hmono : ((Finset.Iic s.X).filter Nat.Prime).card ≤ ((Finset.Iic X').filter Nat.Prime).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Iic_subset_Iic.mpr hX_lt.le))
    have := s.hP_card; omega
  have hQ'_card3 : ((Finset.Iic X').filter Nat.Prime).card ≤ 3 * Q'.card := by
    have hpi_s := card_primes_Iic s.X; have hpi_X' := card_primes_Iic X'
    have := s.hQ_card; omega
  exact
    { next :=
        { X := X'
          P := P'
          Q := Q'
          hX_ge := hX'_spec.2.1
          hX_4000 := hX'_spec.2.2.1
          hX_log := hX'_spec.2.2.2.1
          hX_ratio := hX'_spec.2.2.2.2.1
          hunion := hunion'
          hdisj := hdisj'
          hP_card := hP'_card3
          hQ_card := hQ'_card3 }
      t := t
      hX_lt := hX_lt
      hP_eq := hP'_filter.symm
      hQ_eq := hQ'_filter.symm
      ht1 := ht1
      hnt_le := hnt_le
      htrans := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have han : a ≤ n := (Finset.mem_Icc.mp ha).2
        constructor
        · rintro ⟨q, hqQ', hqa⟩
          have hq_le_a : q ≤ a := Nat.le_of_dvd (by omega) hqa
          have hZX : Z ≤ s.X := Nat.div_le_self _ _
          have hq_in_Q : q ∈ s.Q := hQ'_filter ▸ Finset.mem_filter.mpr ⟨hqQ', by omega⟩
          have hq_in_Qlo : q ∈ Q_lo := Finset.mem_filter.mpr ⟨hq_in_Q, by omega⟩
          exact ⟨q, hqQ', Nat.dvd_add hqa (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hq_in_Qlo) m)⟩
        · rintro ⟨q, hqQ', hqat⟩
          by_cases hqX : q ≤ s.X
          · have hq_in_Q : q ∈ s.Q := hQ'_filter ▸ Finset.mem_filter.mpr ⟨hqQ', hqX⟩
            by_cases hqZ : q ≤ Z
            · have hq_in_Qlo : q ∈ Q_lo := Finset.mem_filter.mpr ⟨hq_in_Q, hqZ⟩
              have hdvd : q ∣ t := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hq_in_Qlo) m
              exact ⟨q, hqQ', (Nat.dvd_add_left hdvd).mp hqat⟩
            · exact False.elim (hm_spec.2 a ha q (Finset.mem_filter.mpr ⟨hq_in_Q, by omega⟩) hqat)
          · have hqp : q.Prime := (Finset.mem_filter.mp (hunion' ▸ Finset.mem_union_right _ hqQ')).2
            have hqB : q ∈ B := Finset.mem_biUnion.mpr
              ⟨a, ha, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqat, by omega⟩, by omega⟩⟩
            exact False.elim (Finset.disjoint_left.mp hdisj'
              (Finset.mem_union_left _ (Finset.mem_union_right _ hqB)) hqQ')
      hdens := by
        dsimp only
        intro x hx1 hx2
        have hx_split := hsplit x hx1 hx2
        have hmono : ((Finset.Iic s.X).filter Nat.Prime).card ≤ ((Finset.Iic x).filter Nat.Prime).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Iic_subset_Iic.mpr hx1.le))
        have hpi_s := card_primes_Iic s.X
        have := s.hP_card; have := s.hQ_card
        constructor <;> omega }

private noncomputable def stageSeq (N₀ : ℕ) (hN₀ : 100 ≤ N₀)
    (hcheb : ∀ n : ℕ, N₀ ≤ n →
      (1 / 4 : ℝ) * ((n : ℝ) / Real.log n) ≤ (π n : ℝ) ∧
      (π n : ℝ) ≤ 2 * ((n : ℝ) / Real.log n)) :
    (k : ℕ) → Stage N₀ k
  | 0 => initStage N₀ hN₀ (fun n hn ↦ (hcheb n hn).1)
  | k + 1 => (makeStep N₀ hN₀ hcheb (stageSeq N₀ hN₀ hcheb k)).next

end Proof675PartII

section
open Finset Real
open scoped Nat.Prime

/--
If we partition all primes into $P\sqcup Q$, such that each set contains $\gg x/\log x$ many
primes $\leq x$ for all large $x$, then can the set of integers only divisible by primes from
$P$ have the translation property?

We read "can" as: is there such a partition for which this set (which contains $1$) has the
translation property?
-/
@[category research solved, question, AMS 11]
theorem erdos_675.parts.ii :
    ∃ P : Set ℕ, P ⊆ {p : ℕ | p.Prime} ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop] (fun x ↦ ((P ∩ Set.Iic x).ncard : ℝ)) ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
        (fun x ↦ ((({p : ℕ | p.Prime} \ P) ∩ Set.Iic x).ncard : ℝ)) ∧
      HasTranslationProperty (composedOf P) := by
  obtain ⟨N₀, hN₀, hcheb⟩ := exists_chebyshev_threshold
  let S := stageSeq N₀ hN₀ hcheb
  have hstep : ∀ k : ℕ, S (k + 1) = (makeStep N₀ hN₀ hcheb (S k)).next := fun _ ↦ rfl
  have hX_strict : StrictMono (fun k ↦ (S k).X) :=
    strictMono_nat_of_lt_succ fun k ↦ (makeStep N₀ hN₀ hcheb (S k)).hX_lt
  have hP_agree : ∀ j k : ℕ, j ≤ k → (S j).P = (S k).P.filter (· ≤ (S j).X) := by
    intro j k hjk
    induction hjk with
    | refl =>
      exact (Finset.filter_true_of_mem fun p hp ↦
        Finset.mem_Iic.mp (Finset.mem_filter.mp ((S j).hunion ▸ Finset.mem_union_left _ hp)).1).symm
    | @step m hm ih =>
      rw [ih, (makeStep N₀ hN₀ hcheb (S m)).hP_eq, ← hstep m, Finset.filter_filter]
      congr 1; ext p
      have hle : (S j).X ≤ (S m).X := hX_strict.monotone hm
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hle, h⟩⟩
  have hQ_agree : ∀ j k : ℕ, j ≤ k → (S j).Q = (S k).Q.filter (· ≤ (S j).X) := by
    intro j k hjk
    induction hjk with
    | refl =>
      exact (Finset.filter_true_of_mem fun p hp ↦
        Finset.mem_Iic.mp (Finset.mem_filter.mp ((S j).hunion ▸ Finset.mem_union_right _ hp)).1).symm
    | @step m hm ih =>
      rw [ih, (makeStep N₀ hN₀ hcheb (S m)).hQ_eq, ← hstep m, Finset.filter_filter]
      congr 1; ext p
      have hle : (S j).X ≤ (S m).X := hX_strict.monotone hm
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hle, h⟩⟩
  let P : Set ℕ := ⋃ k : ℕ, ((S k).P : Set ℕ)
  let Q : Set ℕ := ⋃ k : ℕ, ((S k).Q : Set ℕ)
  have hP_sub : P ⊆ {p : ℕ | p.Prime} := by
    intro p hpP
    obtain ⟨k, hpk⟩ := Set.mem_iUnion.mp hpP
    exact (Finset.mem_filter.mp ((S k).hunion ▸ Finset.mem_union_left _ (Finset.mem_coe.mp hpk))).2
  have hPQ_disj : Disjoint P Q := by
    rw [Set.disjoint_left]
    intro p hpP hpQ
    obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp hpP
    obtain ⟨k, hqk⟩ := Set.mem_iUnion.mp hpQ
    have hp' : p ∈ (S (max j k)).P :=
      (Finset.mem_filter.mp (hP_agree j (max j k) (le_max_left _ _) ▸ Finset.mem_coe.mp hpj)).1
    have hq' : p ∈ (S (max j k)).Q :=
      (Finset.mem_filter.mp (hQ_agree k (max j k) (le_max_right _ _) ▸ Finset.mem_coe.mp hqk)).1
    exact Finset.disjoint_left.mp (S (max j k)).hdisj hp' hq'
  have hQ_eq : {p : ℕ | p.Prime} \ P = Q := by
    ext p; constructor
    · rintro ⟨hp, hp_notP⟩
      have hmem : p ∈ (S p).P ∪ (S p).Q := by
        rw [(S p).hunion]; exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hX_strict.id_le p), hp⟩
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact False.elim (hp_notP (Set.mem_iUnion.mpr ⟨p, h1⟩))
      · exact Set.mem_iUnion.mpr ⟨p, h2⟩
    · intro hq
      obtain ⟨k, hqk⟩ := Set.mem_iUnion.mp hq
      have hp : p.Prime := (Finset.mem_filter.mp ((S k).hunion ▸ Finset.mem_union_right _ hqk)).2
      exact ⟨hp, fun hpP ↦ Set.disjoint_left.mp hPQ_disj hpP hq⟩
  have hP_inter : ∀ k x : ℕ, x ≤ (S k).X →
      P ∩ Set.Iic x = (((S k).P.filter (· ≤ x) : Finset ℕ) : Set ℕ) := by
    intro k x hxk; ext p
    simp only [Set.mem_inter_iff, Set.mem_Iic, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨hpP, hpx⟩
      obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp hpP
      have hp_m : p ∈ (S (max j k)).P :=
        (Finset.mem_filter.mp (hP_agree j (max j k) (le_max_left _ _) ▸ hpj)).1
      have hp_k : p ∈ (S k).P := by
        rw [hP_agree k (max j k) (le_max_right _ _)]
        exact Finset.mem_filter.mpr ⟨hp_m, hpx.trans hxk⟩
      exact ⟨hp_k, hpx⟩
    · rintro ⟨hpk, hpx⟩; exact ⟨Set.mem_iUnion.mpr ⟨k, hpk⟩, hpx⟩
  have hQ_inter : ∀ k x : ℕ, x ≤ (S k).X →
      Q ∩ Set.Iic x = (((S k).Q.filter (· ≤ x) : Finset ℕ) : Set ℕ) := by
    intro k x hxk; ext p
    simp only [Set.mem_inter_iff, Set.mem_Iic, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨hqQ, hqx⟩
      obtain ⟨j, hqj⟩ := Set.mem_iUnion.mp hqQ
      have hq_m : p ∈ (S (max j k)).Q :=
        (Finset.mem_filter.mp (hQ_agree j (max j k) (le_max_left _ _) ▸ hqj)).1
      have hq_k : p ∈ (S k).Q := by
        rw [hQ_agree k (max j k) (le_max_right _ _)]
        exact Finset.mem_filter.mpr ⟨hq_m, hqx.trans hxk⟩
      exact ⟨hq_k, hqx⟩
    · rintro ⟨hqk, hqx⟩; exact ⟨Set.mem_iUnion.mpr ⟨k, hqk⟩, hqx⟩
  have hdens_both : ∀ x : ℕ, (S 0).X ≤ x →
      π x ≤ 4 * (P ∩ Set.Iic x).ncard ∧ π x ≤ 4 * (Q ∩ Set.Iic x).ncard := by
    intro x hx0
    rcases eq_or_lt_of_le hx0 with rfl | hx_gt
    · rw [hP_inter 0 (S 0).X le_rfl, hQ_inter 0 (S 0).X le_rfl,
        Set.ncard_coe_finset, Set.ncard_coe_finset, ← card_primes_Iic,
        (hP_agree 0 0 le_rfl).symm, (hQ_agree 0 0 le_rfl).symm]
      have := (S 0).hP_card; have := (S 0).hQ_card; omega
    · have hex : ∃ k : ℕ, x ≤ (S k).X := ⟨x, hX_strict.id_le x⟩
      let k := Nat.find hex
      have hk_le : x ≤ (S k).X := Nat.find_spec hex
      have hk_pos : 0 < k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0] at hk_le; omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      rw [hj] at hk_le
      have hj_lt : (S j).X < x := by
        by_contra hle; exact Nat.find_min hex (by omega : j < k) (not_lt.mp hle)
      have hd := (makeStep N₀ hN₀ hcheb (S j)).hdens x hj_lt hk_le
      rw [← hstep j] at hd
      rw [hP_inter (j + 1) x hk_le, hQ_inter (j + 1) x hk_le,
        Set.ncard_coe_finset, Set.ncard_coe_finset, ← card_primes_Iic]
      exact hd
  refine ⟨P, hP_sub, ?_, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨16, ?_⟩
    filter_upwards [eventually_ge_atTop (S 0).X] with x hx
    have hxN₀ : N₀ ≤ x := (S 0).hX_ge.trans hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have h1 := (hcheb x hxN₀).1
    have h2 : (π x : ℝ) ≤ 4 * ((P ∩ Set.Iic x).ncard : ℝ) := by exact_mod_cast (hdens_both x hx).1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith
  · rw [hQ_eq, Asymptotics.isBigO_iff]
    refine ⟨16, ?_⟩
    filter_upwards [eventually_ge_atTop (S 0).X] with x hx
    have hxN₀ : N₀ ≤ x := (S 0).hX_ge.trans hx
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have h1 := (hcheb x hxN₀).1
    have h2 : (π x : ℝ) ≤ 4 * ((Q ∩ Set.Iic x).ncard : ℝ) := by exact_mod_cast (hdens_both x hx).2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨1, le_rfl, fun a ha1 ha0 ↦ by omega⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      let st := makeStep N₀ hN₀ hcheb (S k)
      refine ⟨st.t, st.ht1, fun a ha1 han ↦ ?_⟩
      have htr := st.htrans a (Finset.mem_Icc.mpr ⟨ha1, han⟩)
      have hnt : a + st.t ≤ (S (k + 1)).X := by
        have h1 : k + 1 + st.t ≤ st.next.X := st.hnt_le
        change a + st.t ≤ st.next.X
        omega
      have hchar : ∀ m : ℕ, 0 < m → m ≤ (S (k + 1)).X →
          (m ∈ composedOf P ↔ ¬ ∃ q ∈ (S (k + 1)).Q, q ∣ m) := by
        intro m hm_pos hm_le
        change (0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P) ↔ _
        simp only [hm_pos, true_and]
        constructor
        · rintro hcomp ⟨q, hqQ, hqm⟩
          have hqp := (Finset.mem_filter.mp ((S (k + 1)).hunion ▸ Finset.mem_union_right _ hqQ)).2
          exact Set.disjoint_left.mp hPQ_disj (hcomp q hqp hqm) (Set.mem_iUnion.mpr ⟨k + 1, hqQ⟩)
        · intro hno q hqp hqm
          have hq_le : q ≤ (S (k + 1)).X := (Nat.le_of_dvd hm_pos hqm).trans hm_le
          have hq_mem : q ∈ (S (k + 1)).P ∪ (S (k + 1)).Q := by
            rw [(S (k + 1)).hunion]; exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hq_le, hqp⟩
          rcases Finset.mem_union.mp hq_mem with h1 | h2
          · exact Set.mem_iUnion.mpr ⟨k + 1, h1⟩
          · exact False.elim (hno ⟨q, h2, hqm⟩)
      rw [hchar a (by omega) (by omega), hchar (a + st.t) (by omega) hnt, hstep k]
      exact not_congr htr

end

/--
If $A$ is the set of squarefree numbers then how fast does the minimal such $t_n$ grow? Is it
true that $t_n>\exp(n^c)$ for some constant $c>0$?

We ask for the inequality for all sufficiently large $n$, since $t_1 = 1$.

Ho [Ho26] proved that the answer is yes: for every fixed $0 < c < 25/72$, $t_n > \exp(n^c)$ for
all sufficiently large $n$ (Theorem 1.2 and Corollary 3.2); see also the
[forum discussion](https://www.erdosproblems.com/forum/thread/675#post-6002).
-/
@[category research solved, question, AMS 11]
theorem erdos_675.parts.iii :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ c) < (minTranslation {m : ℕ | Squarefree m} n : ℝ) := by
  sorry

/--
Elementary sieve theory implies that the set of squarefree numbers has the translation property
(as remarked on erdosproblems.com).
-/
@[category research solved, AMS 11]
theorem erdos_675.variants.squarefree : HasTranslationProperty {m : ℕ | Squarefree m} := by
  sorry

open scoped Classical in
/--
Let $B \subseteq \mathbb{N}$ be a set of pairwise coprime integers with
$$\sum_{b \in B,\ b < x} \frac{1}{b} = o(\log \log x).$$
Then $A = \{n : b \nmid n \text{ for all } b \in B\}$ has the translation property.
As remarked on erdosproblems.com, this follows from Brun's sieve, and Erdős did not know what
happens if the condition on the sum is weakened or dropped.
-/
@[category research solved, AMS 11]
theorem erdos_675.variants.brun (B : Set ℕ) (hB : B.Pairwise Nat.Coprime)
    (hsum : (fun x : ℕ ↦ ∑ b ∈ Finset.range x with b ∈ B, (1 : ℝ) / (b : ℝ)) =o[atTop]
      fun x : ℕ ↦ Real.log (Real.log (x : ℝ))) :
    HasTranslationProperty {n : ℕ | ∀ b ∈ B, ¬ b ∣ n} := by
  sorry

/--
Let $E = \{x^2 + y^2 : x, y \in \mathbb{N}\}$. If $t$ is an $n$-shift for $E$, that is
$t \geq 1$ and $a \in E \iff a + t \in E$ for all $1 \leq a \leq n$, then every prime
$p \equiv 3 \pmod 4$ with $5(p-1)^2 \leq 4n$ divides $t$.

Hence every $n$-shift is a multiple of the product of these primes. Together with a
Mertens-type lower bound for primes $\equiv 3 \pmod 4$ this gives $t > \exp(n^c)$ for every
$c < 1/2$ and all large $n$. The argument follows Lemmas 6 and 7 of [Li26], with the witnesses $x^2 + y^2$ and
$x^2 + (p - y)^2$ in place of the primes from Linnik's theorem used there.
-/
@[category research solved, AMS 11]
theorem erdos_675.variants.sumsOfTwoSquares_prime_dvd_shift {p n t : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) (hpn : 5 * (p - 1) ^ 2 ≤ 4 * n)
    (ht : IsTranslation {m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2} n t) : p ∣ t := by
  have := Fact.mk hp
  -- If `1 ≤ X ^ 2 + Y ^ 2 ≤ n` and `p` divides `X ^ 2 + Y ^ 2 + t = u ^ 2 + v ^ 2`, then
  -- `p ∣ u` and `p ∣ v` since `-1` is not a square mod `p`, so `p ^ 2 ∣ X ^ 2 + Y ^ 2 + t`.
  have lift (X Y : ℕ) (h1 : 1 ≤ X ^ 2 + Y ^ 2) (hn : X ^ 2 + Y ^ 2 ≤ n)
      (hd : p ∣ X ^ 2 + Y ^ 2 + t) : p ^ 2 ∣ X ^ 2 + Y ^ 2 + t := by
    obtain ⟨u, v, huv⟩ : ∃ u v : ℕ, _ = u ^ 2 + v ^ 2 := (ht.2 _ h1 hn).1 ⟨X, Y, rfl⟩
    have h := (ZMod.natCast_eq_zero_iff _ p).2 (huv ▸ hd)
    push_cast at h
    have hv : (v : ZMod p) = 0 := by_contra fun hv ↦
      ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hv (eq_neg_of_add_eq_zero_left h) hp4
    rw [hv, zero_pow two_ne_zero, add_zero, pow_eq_zero_iff two_ne_zero] at h
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff u p).1 h
    obtain ⟨l, hl⟩ := (ZMod.natCast_eq_zero_iff v p).1 hv
    exact ⟨k ^ 2 + l ^ 2, by rw [huv, hk, hl]; ring⟩
  by_contra hpt
  -- write `-t = x ^ 2 + y ^ 2` in `ZMod p` with `y ≠ 0`
  obtain ⟨x, y, hxy, hy⟩ : ∃ x y : ZMod p, x ^ 2 + y ^ 2 = -t ∧ y ≠ 0 := by
    obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-t)
    by_cases hb : b = 0
    · refine ⟨b, a, by rw [← hab, hb]; ring, fun ha ↦ hpt ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, ← neg_eq_zero, ← hab, ha, hb]; ring
    · exact ⟨a, b, hab, hb⟩
  -- lift `x, y` to `0 ≤ X ≤ (p - 1) / 2` and `1 ≤ Y ≤ (p - 1) / 2` with the same squares
  have sq_eq (z : ZMod p) : ((z.valMinAbs.natAbs : ℕ) : ZMod p) ^ 2 = z ^ 2 := by
    rw [ZMod.natCast_natAbs_valMinAbs]; split_ifs <;> ring
  set X := x.valMinAbs.natAbs
  set Y := y.valMinAbs.natAbs
  have hX : X ≤ p / 2 := ZMod.natAbs_valMinAbs_le x
  have hY : Y ≤ p / 2 := ZMod.natAbs_valMinAbs_le y
  have hY0 : Y ≠ 0 := by simpa [Y, ZMod.valMinAbs_eq_zero] using hy
  -- the witnesses `a = X ^ 2 + Y ^ 2 < b = X ^ 2 + (p - Y) ^ 2 ≤ n` are both `≡ -t (mod p)`
  have hab := Nat.pow_le_pow_left (show Y ≤ p - Y by omega) 2
  have h1 := Nat.pow_le_pow_left (show 2 * X ≤ p - 1 by omega) 2
  have h2 := Nat.pow_le_pow_left (show p - Y ≤ p - 1 by omega) 2
  have hY1 := Nat.one_le_pow 2 Y (by omega)
  rw [mul_pow] at h1
  have ha := lift X Y (by omega) (by omega) <| (ZMod.natCast_eq_zero_iff _ _).1 <| by
    push_cast; rw [sq_eq, sq_eq, hxy, neg_add_cancel]
  have hb := lift X (p - Y) (by omega) (by omega) <| (ZMod.natCast_eq_zero_iff _ _).1 <| by
    push_cast [Nat.cast_sub (by omega : Y ≤ p)]
    rw [ZMod.natCast_self, zero_sub, neg_sq, sq_eq, sq_eq, hxy, neg_add_cancel]
  -- but `b - a = p * (p - 2 * Y)` is not divisible by `p ^ 2`
  rw [show X ^ 2 + (p - Y) ^ 2 + t = X ^ 2 + Y ^ 2 + t + p * (p - 2 * Y) by
    zify [(by omega : Y ≤ p), (by omega : 2 * Y ≤ p)]; ring, Nat.dvd_add_right ha, sq] at hb
  have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mul_dvd_mul_left hp.pos hb)
  omega

end Erdos675
