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
# Rota's unimodality conjecture (1971)

*References:*
* [Ro71] Rota, G.-C. (1971). "Combinatorial theory, old and new."
  *Actes du Congrès International des Mathématiciens (Nice, 1970)*, Tome 3, pp. 229--233.
* [Ma72] Mason, J. H. (1972). "Matroids: unimodal conjectures and Motzkin's theorem."
  In *Combinatorics (Proc. Conf. Combinatorial Math., Math. Inst., Oxford, 1972)*, pp. 207--220.
* [We76] Welsh, D. J. A. (1976). *Matroid Theory*. Academic Press, London.
* [BrHu20] Brändén, P. and Huh, J. (2020). "Lorentzian polynomials."
  *Annals of Mathematics* 192 (3), pp. 821--891.
-/

@[expose] public section

namespace RotaUnimodalityConjecture

/-- The $k$-th Whitney number of the second kind $W_k(M)$ of a matroid $M$, defined as the
number of flats of $M$ of rank $k$. -/
noncomputable def whitneySecond {α : Type*} (M : Matroid α) (k : ℕ) : ℕ :=
  {F : Set α | M.IsFlat F ∧ M.eRk F = k}.ncard

/-- A sequence $a : \mathbb{N} \to \mathbb{N}$ is unimodal on $\{0, \dots, r\}$ if there exists
an index $m \le r$ such that $a$ is nondecreasing on $\{0, \dots, m\}$ and nonincreasing on
$\{m, \dots, r\}$. -/
def IsUnimodal (a : ℕ → ℕ) (r : ℕ) : Prop :=
  ∃ m ≤ r,
    (∀ i j, i ≤ j → j ≤ m → a i ≤ a j) ∧
    (∀ i j, m ≤ i → i ≤ j → j ≤ r → a j ≤ a i)

/-- A sequence $a : \mathbb{N} \to \mathbb{N}$ is log-concave on $\{0, \dots, r\}$ if
$a(k - 1) \cdot a(k + 1) \le a(k)^2$ for all $1 \le k < r$. -/
def IsLogConcave (a : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k < r → a (k - 1) * a (k + 1) ≤ a k * a k

/--
**Rota's unimodality conjecture (1971).**

For every finite matroid $M$ of rank $r$, the sequence of Whitney numbers of the second kind
$W_0(M), W_1(M), \dots, W_r(M)$ is unimodal.
-/
@[category research open, AMS 5]
theorem rota_unimodality_conjecture {α : Type} [Fintype α] (M : Matroid α) :
    IsUnimodal (whitneySecond M) M.eRank.toNat := by
  sorry

/--
**Mason–Welsh log-concavity conjecture (1972/1976).**

For every finite matroid $M$ of rank $r$, the sequence of Whitney numbers of the second kind
$W_0(M), W_1(M), \dots, W_r(M)$ is log-concave:
$W_{k - 1}(M) \cdot W_{k + 1}(M) \le W_k(M)^2$ for all $1 \le k < r$.
-/
@[category research open, AMS 5]
theorem rota_unimodality_conjecture.variants.log_concave {α : Type} [Fintype α] (M : Matroid α) :
    IsLogConcave (whitneySecond M) M.eRank.toNat := by
  sorry

/-- Every positive log-concave sequence on $\{0, \dots, r\}$ is unimodal on $\{0, \dots, r\}$. -/
@[category test, AMS 5]
theorem isUnimodal_of_isLogConcave_pos {a : ℕ → ℕ} {r : ℕ}
    (hlc : IsLogConcave a r) (hpos : ∀ k ≤ r, 0 < a k) :
    IsUnimodal a r := by
  classical
  have hex : ∃ m, m = r ∨ a (m + 1) ≤ a m := ⟨r, Or.inl rfl⟩
  let m := Nat.find hex
  have hm_spec : m = r ∨ a (m + 1) ≤ a m := Nat.find_spec hex
  have hm_le : m ≤ r := Nat.find_min' hex (Or.inl rfl)
  have hstep_inc : ∀ i, i < m → a i ≤ a (i + 1) := by
    intro i hi
    have hnot := Nat.find_min hex hi
    push Not at hnot
    exact le_of_lt hnot.2
  have hstep_dec : ∀ k, m ≤ k → k < r → a (k + 1) ≤ a k := by
    intro k hmk hkr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    induction d with
    | zero =>
      simp only [add_zero] at hkr ⊢
      rcases hm_spec with hmr | hle
      · omega
      · exact hle
    | succ d ih =>
      have hprev : a (m + d + 1) ≤ a (m + d) := ih (by omega) (by omega)
      have hlc_step := hlc (m + d + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hlc_step
      have hpos_k : 0 < a (m + d) := hpos (m + d) (by omega)
      have hmul : a (m + d) * a (m + d + 2) ≤ a (m + d) * a (m + d + 1) := by
        calc a (m + d) * a (m + d + 2)
            ≤ a (m + d + 1) * a (m + d + 1) := hlc_step
          _ ≤ a (m + d) * a (m + d + 1) := Nat.mul_le_mul_right _ hprev
      exact Nat.le_of_mul_le_mul_left hmul hpos_k
  refine ⟨m, hm_le, ?_, ?_⟩
  · intro i j hij hjm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      exact le_trans (ih (by omega) (by omega)) (hstep_inc (i + d) (by omega))
  · intro i j hmi hij hjr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      exact le_trans (hstep_dec (i + d) (by omega) (by omega)) (ih (by omega) (by omega))

/-- For any finite matroid $M$ and $k > \operatorname{rank}(M)$, the $k$-th Whitney number of
the second kind is $0$. -/
@[category test, AMS 5]
theorem whitneySecond_eq_zero_of_gt_rank {α : Type} [Fintype α] (M : Matroid α) {k : ℕ}
    (hk : M.eRank.toNat < k) : whitneySecond M k = 0 := by
  unfold whitneySecond
  have hempty : {F : Set α | M.IsFlat F ∧ M.eRk F = k} = ∅ := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hF
    have hle : M.eRk F ≤ M.eRank := M.eRk_le_eRank F
    rw [hF] at hle
    have hfin : M.eRank ≠ ⊤ := by
      have h1 : M.eRank ≤ M.E.encard := M.eRank_le_encard_ground
      have h2 : M.E.encard < ⊤ := Set.encard_lt_top_iff.mpr (Set.toFinite M.E)
      exact ne_of_lt (lt_of_le_of_lt h1 h2)
    have htoNat : k ≤ M.eRank.toNat := by
      have := ENat.toNat_le_toNat hle hfin
      simpa using this
    omega
  rw [hempty, Set.ncard_empty]

/-- For the free matroid on $\operatorname{Fin} n$, the $k$-th Whitney number of the second kind
is the binomial coefficient $\binom{n}{k}$. -/
@[category test, AMS 5]
theorem whitneySecond_freeOn (n k : ℕ) :
    whitneySecond (Matroid.freeOn (Set.univ : Set (Fin n))) k = Nat.choose n k := by
  unfold whitneySecond
  have hset : {F : Set (Fin n) | (Matroid.freeOn (Set.univ : Set (Fin n))).IsFlat F ∧
      (Matroid.freeOn (Set.univ : Set (Fin n))).eRk F = k} =
      {F : Set (Fin n) | F.ncard = k} := by
    ext F
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hF⟩
      have h1 : (Matroid.freeOn (Set.univ : Set (Fin n))).eRk F = F.encard := by
        have hI : (Matroid.freeOn (Set.univ : Set (Fin n))).Indep F :=
          Matroid.freeOn_indep (Set.subset_univ F)
        exact hI.eRk_eq_encard
      rw [h1] at hF
      have := congrArg ENat.toNat hF
      simpa [Set.ncard_def] using this
    · intro hF
      have hI : (Matroid.freeOn (Set.univ : Set (Fin n))).Indep F :=
        Matroid.freeOn_indep (Set.subset_univ F)
      refine ⟨?_, ?_⟩
      · refine ⟨?_, Set.subset_univ F⟩
        intro I X hIF hIX
        have hXE : X ⊆ Set.univ := Set.subset_univ X
        have hX_indep : (Matroid.freeOn (Set.univ : Set (Fin n))).Indep X :=
          Matroid.freeOn_indep hXE
        have hI_eq_X : I = X := hIX.eq_of_subset_indep hX_indep hIX.subset Set.Subset.rfl
        rw [← hI_eq_X]
        exact hIF.subset
      · rw [hI.eRk_eq_encard, ← hF, Set.Finite.cast_ncard_eq (Set.toFinite F)]
  rw [hset]
  have hbij : {F : Set (Fin n) | F.ncard = k}.ncard =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun F _ => (Set.toFinite F).toFinset) ?_ ?_ ?_
    · intro F hF
      simp only [Set.mem_ofPred_eq] at hF
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [← Set.ncard_eq_toFinset_card F (Set.toFinite F)]
      exact hF
    · intro F₁ F₂ _ _ heq
      ext x
      have := Finset.ext_iff.mp heq x
      simpa using this
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      refine ⟨(s : Set (Fin n)), ?_, ?_⟩
      · simp [Set.ncard_coe_finset, hs]
      · ext x; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The binomial coefficients $k \mapsto \binom{n}{k}$ are log-concave on $\{0, \dots, n\}$. -/
@[category test, AMS 5]
theorem isLogConcave_choose (n : ℕ) : IsLogConcave (fun k => Nat.choose n k) n := by
  intro k hk1 hkn
  have h1 : k * Nat.choose n k = (n - (k - 1)) * Nat.choose n (k - 1) := by
    have := Nat.choose_succ_right_eq n (k - 1)
    have hk : k - 1 + 1 = k := by omega
    rw [hk] at this
    linarith
  have h2 : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
    have := Nat.choose_succ_right_eq n k
    linarith
  have hprod : (n - (k - 1)) * (k + 1) * (Nat.choose n (k - 1) * Nat.choose n (k + 1)) =
      k * (n - k) * (Nat.choose n k * Nat.choose n k) := by
    calc (n - (k - 1)) * (k + 1) * (Nat.choose n (k - 1) * Nat.choose n (k + 1))
        = ((n - (k - 1)) * Nat.choose n (k - 1)) * ((k + 1) * Nat.choose n (k + 1)) := by ring
      _ = (k * Nat.choose n k) * ((n - k) * Nat.choose n k) := by rw [← h1, h2]
      _ = k * (n - k) * (Nat.choose n k * Nat.choose n k) := by ring
  have hcoeff : k * (n - k) ≤ (n - (k - 1)) * (k + 1) := by
    have hnk : n - k ≤ n - (k - 1) := by omega
    have hk_le : k ≤ k + 1 := Nat.le_succ k
    rw [mul_comm k (n - k)]
    exact Nat.mul_le_mul hnk hk_le
  have hpos : 0 < (n - (k - 1)) * (k + 1) := by
    have : 0 < n - (k - 1) := by omega
    positivity
  have hle : (n - (k - 1)) * (k + 1) * (Nat.choose n (k - 1) * Nat.choose n (k + 1)) ≤
      (n - (k - 1)) * (k + 1) * (Nat.choose n k * Nat.choose n k) := by
    rw [hprod]
    exact Nat.mul_le_mul_right _ hcoeff
  exact Nat.le_of_mul_le_mul_left hle hpos

/-- Rota's unimodality conjecture holds for every finite free matroid. -/
@[category test, AMS 5]
theorem rota_unimodality_freeOn (n : ℕ) :
    IsUnimodal (whitneySecond (Matroid.freeOn (Set.univ : Set (Fin n))))
      (Matroid.freeOn (Set.univ : Set (Fin n))).eRank.toNat := by
  have hrank : (Matroid.freeOn (Set.univ : Set (Fin n))).eRank.toNat = n := by
    have hI : (Matroid.freeOn (Set.univ : Set (Fin n))).Indep Set.univ :=
      Matroid.freeOn_indep Set.Subset.rfl
    have hE : (Matroid.freeOn (Set.univ : Set (Fin n))).eRank =
        (Set.univ : Set (Fin n)).encard := by
      rw [← Matroid.eRk_ground, Matroid.freeOn_ground, hI.eRk_eq_encard]
    rw [hE]
    simp
  rw [hrank]
  have hfn : whitneySecond (Matroid.freeOn (Set.univ : Set (Fin n))) = fun k => Nat.choose n k :=
    funext (whitneySecond_freeOn n)
  rw [hfn]
  exact isUnimodal_of_isLogConcave_pos (isLogConcave_choose n) (fun k hk => Nat.choose_pos hk)

/-- Rota's unimodality conjecture holds trivially for every finite loopy matroid (rank $0$). -/
@[category test, AMS 5]
theorem rota_unimodality_loopyOn (n : ℕ) :
    IsUnimodal (whitneySecond (Matroid.loopyOn (Set.univ : Set (Fin n))))
      (Matroid.loopyOn (Set.univ : Set (Fin n))).eRank.toNat := by
  have hrank : (Matroid.loopyOn (Set.univ : Set (Fin n))).eRank.toNat = 0 := by
    have h0 : (Matroid.loopyOn (Set.univ : Set (Fin n))).eRank = 0 := by simp
    rw [h0]
    rfl
  rw [hrank]
  refine ⟨0, le_rfl, ?_, ?_⟩
  · intro i j hij hj0
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    simp [hi, hj]
  · intro i j _ hij hj0
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    simp [hi, hj]

end RotaUnimodalityConjecture
