/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 44: Extending Sidon Sets

*References:*
- [erdosproblems.com/44](https://www.erdosproblems.com/44)
- [Si38] Singer, James, A theorem in finite projective geometry and some applications to number
  theory. Trans. Amer. Math. Soc. (1938), 377--385.
-/

@[expose] public section

open Function Set Finset

namespace Erdos44

-- Reference: https://arxiv.org/pdf/2103.15850
/-- The maximum size of a Sidon set in `{1, ..., N}` is less than or equal to `2 * √N`. -/
@[category textbook, AMS 5 11]
theorem maxSidonSubsetCard_icc_bound (N : ℕ) (hN : 1 ≤ N) :
    maxSidonSubsetCard (Icc 1 N) ≤ 2 * Real.sqrt N := by
  have key : maxSidonSubsetCard (Finset.Icc 1 N) ^ 2 ≤ 4 * N := by
    -- Pick a Sidon subset of `{1, ..., N}` of maximal size.
    obtain ⟨B, hB, hBeq⟩ := Finset.exists_mem_eq_sup
      ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ ↦ IsSidon (B : Set ℕ))
      ⟨∅, by simp [IsSidon]⟩ Finset.card
    rw [maxSidonSubsetCard, hBeq]
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB
    obtain ⟨hsub, hsid⟩ := hB
    -- Distinct ordered pairs of elements of `B` have distinct differences, and each difference
    -- lies in `{-N, ..., N}`.
    have hcard : B.offDiag.card ≤ (Finset.Icc (-(N : ℤ)) N).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 : ℤ) - p.2) ?_ ?_
      · rintro ⟨a, b⟩ hab
        rw [Finset.mem_coe, Finset.mem_offDiag] at hab
        have ha' := Finset.mem_Icc.mp (hsub hab.1)
        have hb' := Finset.mem_Icc.mp (hsub hab.2.1)
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc hac
        rw [Finset.mem_coe, Finset.mem_offDiag] at ha hc
        simp only at hac
        have hsum : a + d = c + b := by omega
        rcases hsid a ha.1 c hc.1 d hc.2.1 b ha.2.1 hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · exact absurd h1 ha.2.2
    have hIcc : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    rw [Finset.offDiag_card, hIcc] at hcard
    have hle : B.card ≤ N := by simpa using Finset.card_le_card hsub
    rcases Nat.eq_zero_or_pos B.card with h0 | hpos
    · simp [h0]
    have hkk : B.card ≤ B.card * B.card := Nat.le_mul_of_pos_left _ hpos
    calc B.card ^ 2 = B.card * B.card := sq B.card
      _ ≤ 2 * N + 1 + B.card := by omega
      _ ≤ 4 * N := by omega
  have h1 : ((maxSidonSubsetCard (Finset.Icc 1 N) : ℝ)) ^ 2 ≤ 4 * N := by exact_mod_cast key
  have h2 : (2 : ℝ) * Real.sqrt N = Real.sqrt (4 * N) := by
    rw [show (4 : ℝ) * N = 2 ^ 2 * N by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [h2, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (maxSidonSubsetCard (Finset.Icc 1 N) : ℝ))]
  exact Real.sqrt_le_sqrt h1

/--
**Erdős Problem 44:** Let N ≥ 1 and `A ⊆ {1,…,N}` be a Sidon set. Is it true that, for any ε > 0,
there exist M = M(ε) and `B ⊆ {N+1,…,M}` such that `A ∪ B ⊆ {1,…,M}` is a Sidon set
of size at least `(1−ε)M^{1/2}`?

This problem asks whether any Sidon set can be extended to achieve a density
arbitrarily close to the optimal density for Sidon sets.
-/
@[category research open, question, AMS 5 11]
theorem erdos_44 : ∀ᵉ (N ≥ (1 : ℕ)) (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) →
    ∀ᵉ (ε > (0 : ℝ)), ∃ᵉ (M > N) (B ⊆ Finset.Icc (N + 1) M),
      IsSidon (A ∪ B : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ (A ∪ B).card := by
  sorry

/--
The case where we start with an empty set (constructing large Sidon sets).

The answer is yes. Singer [Si38] constructed Sidon sets of size $q + 1$ in
$\{1, \ldots, q^2 + q + 1\}$ for every prime $q$. Since $p_{n+1}/p_n \to 1$ for consecutive primes,
this gives Sidon sets of size $(1 - o(1))M^{1/2}$ in $\{1, \ldots, M\}$ for every $M$; see
[erdosproblems.com/30](https://www.erdosproblems.com/30).
-/
@[category research solved, question, AMS 5 11]
theorem erdos_44.variants.empty_start : ∀ᵉ (ε > (0 : ℝ)), ∀ᶠ (M : ℕ) in Filter.atTop,
    ∃ᵉ (A ⊆ Finset.Icc 1 M), IsSidon (A : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ A.card := by
  sorry

/-  ## Related results and examples -/

/--
The set `{1, 2, 4, 8, 13}` is a Sidon set in `{1, ..., 13}`.
-/
@[category textbook, AMS 5 11]
theorem example_sidon_set : IsSidon ({1, 2, 4, 8, 13} : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
  rcases hi₁ with rfl | rfl | rfl | rfl | rfl <;>
  rcases hj₁ with rfl | rfl | rfl | rfl | rfl <;>
  rcases hi₂ with rfl | rfl | rfl | rfl | rfl <;>
  rcases hj₂ with rfl | rfl | rfl | rfl | rfl <;>
  simp_all

/--
For any `N`, there exists a Sidon set of size at least `√N/2`.
-/
@[category textbook, AMS 5 11]
theorem sidon_set_lower_bound (N : ℕ) (hN : 1 ≤ N) :
    ∃ᵉ (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) ∧ Real.sqrt N / 2 ≤ A.card := by
  rcases Nat.lt_or_ge N 4 with hN4 | hN4
  · -- small `N`: a singleton suffices
    refine ⟨{1}, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx, Finset.mem_Icc]
      omega
    · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ _
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
      exact Or.inl ⟨hi₁.trans hj₁.symm, hi₂.trans hj₂.symm⟩
    · rw [Finset.card_singleton, Nat.cast_one]
      have h4 : (N : ℝ) ≤ 2 ^ 2 := by norm_num; exact_mod_cast hN4.le
      have := Real.sqrt_le_sqrt h4
      rw [Real.sqrt_sq (by norm_num)] at this
      linarith
  -- Bertrand: a prime `p` with `⌊√N⌋ / 2 < p ≤ ⌊√N⌋`
  set s := Nat.sqrt N with hs
  have hs2 : 2 ≤ s := Nat.le_sqrt.2 (by omega)
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul (s / 2) (by omega)
  have := Fact.mk hp
  have hpN : p ^ 2 ≤ N := (Nat.pow_le_pow_left (by omega : p ≤ s) 2).trans (Nat.sqrt_le' N)
  -- Bose–Chowla in `𝔽_{p²}`
  have hcardF : Nat.card (GaloisField p 2) = p ^ 2 := GaloisField.card p 2 (by norm_num)
  set α := algebraMap (ZMod p) (GaloisField p 2) with hα
  obtain ⟨θ, hθ⟩ : ∃ θ : GaloisField p 2, ∀ a : ZMod p, α a ≠ θ := by
    by_contra! h
    have hle := Nat.card_le_card_of_surjective α fun θ ↦ h θ
    rw [hcardF, Nat.card_zmod] at hle
    nlinarith [hp.two_le]
  have hne : ∀ a : ZMod p, θ + α a ≠ 0 := by
    intro a h
    refine hθ (-a) ?_
    rw [map_neg]
    linear_combination -h
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField p 2)ˣ)
  have hpow : ∀ a : ZMod p, ∃ n : ℕ, g ^ n = Units.mk0 _ (hne a) := fun a ↦
    (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hg _))
  choose d hd using hpow
  set e : ZMod p → ℕ := fun a ↦ d a % orderOf g + 1 with he
  have hge : ∀ a, ((g ^ (e a - 1) : (GaloisField p 2)ˣ) : GaloisField p 2) = θ + α a := by
    intro a
    rw [he, Nat.add_sub_cancel, pow_mod_orderOf, hd, Units.val_mk0]
  have hα_inj : Injective α := (algebraMap (ZMod p) (GaloisField p 2)).injective
  have he_inj : Injective e := by
    intro a b hab
    have h := hge a
    rw [hab, hge b] at h
    exact hα_inj (add_left_cancel h).symm
  -- the key identity: `(θ + a)(θ + b)` determines `{a, b}`
  have hkey : ∀ a₁ a₂ b₁ b₂ : ZMod p,
      (θ + α a₁) * (θ + α a₂) = (θ + α b₁) * (θ + α b₂) →
        (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
    intro a₁ a₂ b₁ b₂ h
    by_cases hσ : a₁ + a₂ - b₁ - b₂ = 0
    · have hs' : a₂ = b₁ + b₂ - a₁ := by linear_combination hσ
      have hprod : α (a₁ * a₂) = α (b₁ * b₂) := by
        rw [map_mul, map_mul]
        have hsum : α a₁ + α a₂ = α b₁ + α b₂ := by
          rw [← map_add, ← map_add]
          congr 1
          linear_combination hσ
        linear_combination h - θ * hsum
      have hp' := hα_inj hprod
      have hz : (a₁ - b₁) * (a₁ - b₂) = 0 := by
        rw [hs'] at hp'
        linear_combination -hp'
      rcases mul_eq_zero.1 hz with h1 | h1
      · exact Or.inl ⟨by linear_combination h1, by linear_combination hs' - h1⟩
      · exact Or.inr ⟨by linear_combination h1, by linear_combination hs' - h1⟩
    · exfalso
      refine hθ ((b₁ * b₂ - a₁ * a₂) / (a₁ + a₂ - b₁ - b₂)) ?_
      have hσ' : α (a₁ + a₂ - b₁ - b₂) ≠ 0 := (map_ne_zero α).2 hσ
      rw [map_div₀, div_eq_iff hσ']
      simp only [map_sub, map_add, map_mul]
      linear_combination -h
  refine ⟨Finset.univ.image e, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, -, rfl⟩ := hx
    rw [Finset.mem_Icc]
    have h1 : orderOf g ≤ Nat.card (GaloisField p 2)ˣ := orderOf_le_card
    rw [Nat.card_units, hcardF] at h1
    have h2 := Nat.mod_lt (d a) (orderOf_pos g)
    have h3 : p ^ 2 - 1 ≤ N := (Nat.sub_le _ _).trans hpN
    simp only [he]
    omega
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a₁, rfl⟩ := hi₁
    obtain ⟨b₁, rfl⟩ := hj₁
    obtain ⟨a₂, rfl⟩ := hi₂
    obtain ⟨b₂, rfl⟩ := hj₂
    have hexp : (e a₁ - 1) + (e a₂ - 1) = (e b₁ - 1) + (e b₂ - 1) := by
      simp only [he] at hsum ⊢
      omega
    have hF : (θ + α a₁) * (θ + α a₂) = (θ + α b₁) * (θ + α b₂) := by
      rw [← hge, ← hge, ← hge, ← hge, ← Units.val_mul, ← Units.val_mul, ← pow_add, ← pow_add,
        hexp]
    rcases hkey a₁ a₂ b₁ b₂ hF with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
  · rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, ZMod.card]
    have hsq : Real.sqrt N < s + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact_mod_cast Nat.lt_succ_sqrt' N
    have hps : (s : ℝ) + 1 ≤ 2 * p := by
      have : s + 1 ≤ 2 * p := by omega
      exact_mod_cast this
    linarith


/--
The greedy construction gives a Sidon set `A ⊆ {1, ..., N}` of size at least $N^{1/3}$,
stated here as $N \le |A|^3$. See Section 1 of [arXiv:2103.15850](https://arxiv.org/abs/2103.15850).
-/
@[category textbook, AMS 5 11,
  formal_proof using lean4 at
    "https://github.com/aimer-qz/erdos-406-lean4-certified/blob/0fcaacaf4d1c1a6d726cfb287b4ee78f4e07060c/Erdos44Greedy.lean#L182"]
theorem greedy_sidon_construction (N : ℕ) (hN : 1 ≤ N) :
    ∃ᵉ (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) ∧ N ≤ A.card ^ 3 := by
  sorry

end Erdos44
