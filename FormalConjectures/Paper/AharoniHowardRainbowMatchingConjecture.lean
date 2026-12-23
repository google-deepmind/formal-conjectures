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
# The Aharoni–Howard rainbow matching conjecture

Aharoni and Howard conjectured a rainbow form of the Erdős matching problem. Let
$F_1,\dots,F_t$ be $k$-uniform families on an $n$-element vertex set, with $n \ge kt$. If every
family is larger than the Erdős matching bound
$\max\bigl(\binom{n}{k}-\binom{n-t+1}{k},\binom{kt-1}{k}\bigr)$, then there is a rainbow matching:
pairwise disjoint edges $e_i \in F_i$.

When every family is the same, the statement is the Erdős matching conjecture. The bound is sharp:
the star of all $k$-sets meeting a fixed $(t-1)$-set, and the clique of all $k$-sets inside a fixed
$(kt-1)$-set, both have size equal to the bound and admit no rainbow matching when repeated in every
colour.

Huang, Loh, and Sudakov stated the same explicit threshold independently. The conjecture is known
in several ranges, including $k=2$ and large $n$. Ling proved it whenever $k+t$ is sufficiently
large, so only finitely many parameter triples remain. The general case is still open.

*References:*
* R. Aharoni and D. Howard, *A rainbow $r$-partite version of the Erdős–Ko–Rado theorem*,
  Combin. Probab. Comput. **26** (2017), 321–337.
* H. Huang, P.-S. Loh, and B. Sudakov, *The size of a hypergraph and its matching number*,
  Combin. Probab. Comput. **21** (2012), 442–450.
* P. Erdős, *A problem on independent $r$-tuples*, Ann. Univ. Sci. Budapest. Eötvös Sect. Math.
  **8** (1965), 93–95.
* Z. Ling, *On the Erdős matching conjecture and its rainbow version*,
  [arXiv:2612.27190](https://arxiv.org/abs/2612.27190), 2026.
-/

@[expose] public section

open Finset

namespace AharoniHowardRainbowMatchingConjecture

/-- A rainbow matching selects one edge from each family so that the selected edges are pairwise
disjoint. -/
@[category API, AMS 5]
def HasRainbowMatching {n t : ℕ} (F : Fin t → Finset (Finset (Fin n))) : Prop :=
  ∃ e : Fin t → Finset (Fin n),
    (∀ i, e i ∈ F i) ∧ Pairwise (fun i j => Disjoint (e i) (e j))

/-- The $k$-sets that meet the first $t-1$ vertices. -/
@[category API, AMS 5]
def starFamily (n k t : ℕ) : Finset (Finset (Fin n)) :=
  (univ.powersetCard k).filter fun e => ∃ v : Fin n, v.1 < t - 1 ∧ v ∈ e

/-- The $k$-sets contained in the first $kt-1$ vertices. -/
@[category API, AMS 5]
def cliqueFamily (n k t : ℕ) : Finset (Finset (Fin n)) :=
  (univ.powersetCard k).filter fun e => ∀ v ∈ e, v.1 < k * t - 1

/--
**Aharoni–Howard rainbow matching conjecture.**

Let $1 \le k$, $1 \le t$, and $kt \le n$. If $F_1,\dots,F_t$ are $k$-uniform families on $n$
vertices and
$|F_i| > \max\bigl(\binom{n}{k}-\binom{n-t+1}{k},\binom{kt-1}{k}\bigr)$ for every $i$, then the
families admit a rainbow matching.
-/
@[category research open, AMS 5]
theorem aharoni_howard_rainbow_matching_conjecture :
    ∀ (n k t : ℕ), 1 ≤ k → 1 ≤ t → k * t ≤ n →
      ∀ F : Fin t → Finset (Finset (Fin n)),
        (∀ i, F i ⊆ univ.powersetCard k) →
          (∀ i, max (n.choose k - (n - t + 1).choose k) ((k * t - 1).choose k) < (F i).card) →
            HasRainbowMatching F := by
  sorry

@[category API, AMS 5]
lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    ((univ : Finset (Fin n)).filter fun v => v.1 < m).card = m := by
  classical
  let e : {v : Fin n // v.1 < m} ≃ Fin m :=
    { toFun := fun v => ⟨v.1.1, v.2⟩
      invFun := fun i => ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩, i.2⟩
      left_inv := fun v => Subtype.ext (Fin.ext rfl)
      right_inv := fun i => Fin.ext rfl }
  have hcard : Fintype.card {v : Fin n // v.1 < m} = m := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hfilter : ((univ : Finset (Fin n)).filter fun v => v.1 < m).card =
      Fintype.card {v : Fin n // v.1 < m} := by
    rw [Fintype.card_subtype (fun v : Fin n => v.1 < m)]
  rw [hfilter, hcard]

@[category API, AMS 5]
lemma card_filter_val_ge {n m : ℕ} (hm : m ≤ n) :
    ((univ : Finset (Fin n)).filter fun v => m ≤ v.1).card = n - m := by
  have hsplit :=
    card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun v => v.1 < m)
  have hnot : ((univ : Finset (Fin n)).filter fun v => ¬ v.1 < m) =
      (univ : Finset (Fin n)).filter fun v => m ≤ v.1 := by
    ext v
    simp [not_lt]
  rw [hnot, card_filter_val_lt hm, card_univ, Fintype.card_fin] at hsplit
  omega

@[category API, AMS 5]
lemma starFamily_eq_sdiff {n k t : ℕ} :
    starFamily n k t =
      univ.powersetCard k \
        ((univ : Finset (Fin n)).filter fun v => t - 1 ≤ v.1).powersetCard k := by
  ext e
  constructor
  · intro he
    obtain ⟨heU, v, hv, hve⟩ := mem_filter.1 he
    refine mem_sdiff.2 ⟨heU, ?_⟩
    intro heV
    have hvU : v ∈ (univ : Finset (Fin n)).filter (fun w => t - 1 ≤ w.1) :=
      (mem_powersetCard.1 heV).1 hve
    exact (not_le.2 hv) (mem_filter.1 hvU).2
  · intro he
    obtain ⟨heU, hnot⟩ := mem_sdiff.1 he
    refine mem_filter.2 ⟨heU, ?_⟩
    by_contra hnone
    push Not at hnone
    apply hnot
    refine mem_powersetCard.2 ⟨?_, (mem_powersetCard.1 heU).2⟩
    intro v hv
    exact mem_filter.2 ⟨mem_univ _, le_of_not_gt fun hlt => hnone v hlt hv⟩

/-- The star has $\binom{n}{k}-\binom{n-t+1}{k}$ edges. -/
@[category test, AMS 5]
theorem card_starFamily {n k t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (starFamily n k t).card = n.choose k - (n - t + 1).choose k := by
  have hm : t - 1 ≤ n := by omega
  have hU : ((univ : Finset (Fin n)).filter fun v => t - 1 ≤ v.1).card = n - t + 1 := by
    rw [card_filter_val_ge hm]
    have : t - 1 + 1 = t := Nat.sub_add_cancel ht
    omega
  have hsub :
      ((univ : Finset (Fin n)).filter fun v => t - 1 ≤ v.1).powersetCard k ⊆
        (univ : Finset (Fin n)).powersetCard k :=
    powersetCard_mono (subset_univ _)
  rw [starFamily_eq_sdiff, card_sdiff_of_subset hsub, card_powersetCard, card_powersetCard,
    card_univ, Fintype.card_fin, hU]

@[category API, AMS 5]
lemma cliqueFamily_eq_powersetCard {n k t : ℕ} :
    cliqueFamily n k t =
      ((univ : Finset (Fin n)).filter fun v => v.1 < k * t - 1).powersetCard k := by
  ext e
  constructor
  · intro he
    obtain ⟨heU, hlt⟩ := mem_filter.1 he
    refine mem_powersetCard.2 ⟨?_, (mem_powersetCard.1 heU).2⟩
    intro v hv
    exact mem_filter.2 ⟨mem_univ _, hlt v hv⟩
  · intro he
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 he
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hcard⟩, ?_⟩
    intro v hv
    exact (mem_filter.1 (hsub hv)).2

/-- The clique has $\binom{kt-1}{k}$ edges. -/
@[category test, AMS 5]
theorem card_cliqueFamily {n k t : ℕ} (hN : k * t - 1 ≤ n) :
    (cliqueFamily n k t).card = (k * t - 1).choose k := by
  rw [cliqueFamily_eq_powersetCard, card_powersetCard, card_filter_val_lt hN]

@[category API, AMS 5]
lemma not_hasRainbowMatching_of_forall_mem {n t : ℕ} {F : Fin t → Finset (Finset (Fin n))}
    {S : Finset (Fin n)} (hS : S.card < t)
    (hmeet : ∀ i e, e ∈ F i → ∃ v ∈ e, v ∈ S) :
    ¬ HasRainbowMatching F := by
  rintro ⟨e, he, hdisj⟩
  have hchoose : ∀ i, ∃ v, v ∈ e i ∧ v ∈ S := fun i => hmeet i (e i) (he i)
  choose v hv using hchoose
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (hv i).1 (hij ▸ (hv j).1)
  have himage : (univ.image v).card = t := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hsub : univ.image v ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact (hv i).2
  have := card_le_card hsub
  omega

/-- Repeating the star in every colour gives no rainbow matching. -/
@[category test, AMS 5]
theorem aharoni_howard_star_tight {n k t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (starFamily n k t).card = n.choose k - (n - t + 1).choose k ∧
      ¬ HasRainbowMatching (fun _ : Fin t => starFamily n k t) := by
  refine ⟨card_starFamily ht htn, ?_⟩
  let S := (univ : Finset (Fin n)).filter fun v => v.1 < t - 1
  have hS : S.card = t - 1 := card_filter_val_lt (by omega)
  refine not_hasRainbowMatching_of_forall_mem (S := S) (by omega) ?_
  intro _ e he
  obtain ⟨_, v, hv, hve⟩ := mem_filter.1 he
  exact ⟨v, hve, mem_filter.2 ⟨mem_univ _, hv⟩⟩

/-- Repeating the clique in every colour gives no rainbow matching. -/
@[category test, AMS 5]
theorem aharoni_howard_clique_tight {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hN : k * t - 1 ≤ n) :
    (cliqueFamily n k t).card = (k * t - 1).choose k ∧
      ¬ HasRainbowMatching (fun _ : Fin t => cliqueFamily n k t) := by
  refine ⟨card_cliqueFamily hN, ?_⟩
  rintro ⟨e, he, hdisj⟩
  let Q := (univ : Finset (Fin n)).filter fun v => v.1 < k * t - 1
  have hQ : Q.card = k * t - 1 := card_filter_val_lt hN
  have hsub : ∀ i, e i ⊆ Q := by
    intro i v hv
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (he i)).2 v hv⟩
  have hdisj' : ((univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint e := by
    intro i _ j _ hij
    exact hdisj hij
  have hcard : (univ.biUnion e).card = k * t := by
    rw [card_biUnion hdisj']
    have hcard_e : ∀ i ∈ (univ : Finset (Fin t)), (e i).card = k := fun i _ =>
      (mem_powersetCard.1 (mem_filter.1 (he i)).1).2
    rw [sum_congr rfl hcard_e, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hUnion : univ.biUnion e ⊆ Q := by
    intro v hv
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 hv
    exact hsub i hi
  have hle := card_le_card hUnion
  have hpos : 1 ≤ k * t := Nat.mul_le_mul hk ht
  omega

/-- The conjecture holds for one colour: the bound is zero, so any nonempty family works. -/
@[category test, AMS 5]
theorem aharoni_howard_t_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (F : Fin 1 → Finset (Finset (Fin n)))
    (_hF : ∀ i, F i ⊆ univ.powersetCard k)
    (hcard : ∀ i, max (n.choose k - (n - 1 + 1).choose k) ((k * 1 - 1).choose k) < (F i).card) :
    HasRainbowMatching F := by
  have hbound : max (n.choose k - (n - 1 + 1).choose k) ((k * 1 - 1).choose k) = 0 := by
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel (le_trans hk hkn)
    have h2 : k * 1 - 1 = k - 1 := by omega
    have h3 : (k - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (Nat.sub_lt (by omega) (by omega))
    rw [h1, h2, h3]
    simp
  have hpos : 0 < (F 0).card := by
    have := hcard 0
    rw [hbound] at this
    exact this
  obtain ⟨edge, hedge⟩ := card_pos.mp hpos
  refine ⟨fun _ => edge, fun i => ?_, ?_⟩
  · have : i = 0 := Subsingleton.elim _ _
    simpa [this] using hedge
  · intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim

@[category API, AMS 5]
lemma rainbow_matching_singletons {n : ℕ} :
    ∀ t, ∀ F : Fin t → Finset (Finset (Fin n)),
      (∀ i, F i ⊆ univ.powersetCard 1) →
        (∀ i, t - 1 < (F i).card) →
          HasRainbowMatching F := by
  intro t
  induction t with
  | zero =>
    intro F _ _
    refine Exists.intro (fun i : Fin 0 => nomatch i) ⟨?_, ?_⟩
    · intro i
      exact nomatch i
    · intro i
      exact nomatch i
  | succ t ih =>
    intro F hsub hcard
    have hpos : 0 < (F (Fin.last t)).card := by
      have := hcard (Fin.last t)
      omega
    obtain ⟨edge, hedge⟩ := card_pos.mp hpos
    have hedge_card : edge.card = 1 := (mem_powersetCard.1 (hsub _ hedge)).2
    obtain ⟨v, hv⟩ := card_eq_one.1 hedge_card
    let F' : Fin t → Finset (Finset (Fin n)) := fun i => (F i.castSucc).erase {v}
    have hsub' : ∀ i, F' i ⊆ univ.powersetCard 1 := by
      intro i e he
      exact hsub _ (erase_subset _ _ he)
    have hcard' : ∀ i, t - 1 < (F' i).card := by
      intro i
      have hbig : t < (F i.castSucc).card := by
        simpa using hcard i.castSucc
      have ht : 0 < t := Nat.zero_lt_of_lt i.2
      have hle : t ≤ (F' i).card := by
        by_cases hmem : {v} ∈ F i.castSucc
        · have herase : (F' i).card + 1 = (F i.castSucc).card := by
            change ((F i.castSucc).erase {v}).card + 1 = (F i.castSucc).card
            exact card_erase_add_one hmem
          have : t + 1 ≤ (F' i).card + 1 := by
            rw [herase]
            exact Nat.succ_le_of_lt hbig
          exact Nat.le_of_succ_le_succ this
        · have hEq : F' i = F i.castSucc := by
            change (F i.castSucc).erase {v} = F i.castSucc
            exact erase_eq_of_notMem hmem
          rw [hEq]
          exact Nat.le_of_lt hbig
      exact lt_of_lt_of_le (Nat.sub_lt ht (by omega)) hle
    obtain ⟨e', he', hdisj'⟩ := ih F' hsub' hcard'
    let e : Fin (t + 1) → Finset (Fin n) := fun i =>
      if h : i.1 < t then e' ⟨i.1, h⟩ else {v}
    refine ⟨e, ?_, ?_⟩
    · intro i
      by_cases h : i.1 < t
      · have hi : i = Fin.castSucc ⟨i.1, h⟩ := Fin.ext rfl
        have hmem : e' ⟨i.1, h⟩ ∈ F (Fin.castSucc ⟨i.1, h⟩) :=
          erase_subset _ _ (he' ⟨i.1, h⟩)
        have hei : e i = e' ⟨i.1, h⟩ := by simp [e, h]
        rw [hei, show F i = F (Fin.castSucc ⟨i.1, h⟩) from congrArg F hi]
        exact hmem
      · have hi : i = Fin.last t := Fin.ext (by simp [Fin.val_last]; omega)
        have he_last : e i = {v} := by simp [e, h]
        rw [he_last, hi, ← hv]
        exact hedge
    · intro i j hij
      by_cases hi : i.1 < t <;> by_cases hj : j.1 < t
      · have hne : (⟨i.1, hi⟩ : Fin t) ≠ ⟨j.1, hj⟩ := by
          intro hEq
          exact hij (Fin.ext (by
            have := congrArg (fun x : Fin t => x.1) hEq
            simpa using this))
        simpa [e, hi, hj] using hdisj' hne
      · have hne : e' ⟨i.1, hi⟩ ≠ {v} := by
          intro hEq
          exact notMem_erase _ _ (hEq ▸ he' ⟨i.1, hi⟩)
        obtain ⟨z, hz⟩ := card_eq_one.1 ((mem_powersetCard.1 (hsub' _ (he' ⟨i.1, hi⟩))).2)
        have hzv : z ≠ v := by
          intro hzv
          exact hne (by simp [hz, hzv])
        have hei : e i = {z} := by simp [e, hi, hz]
        have hej : e j = {v} := by simp [e, hj]
        rw [hei, hej]
        exact disjoint_singleton.2 hzv
      · have hne : e' ⟨j.1, hj⟩ ≠ {v} := by
          intro hEq
          exact notMem_erase _ _ (hEq ▸ he' ⟨j.1, hj⟩)
        obtain ⟨z, hz⟩ := card_eq_one.1 ((mem_powersetCard.1 (hsub' _ (he' ⟨j.1, hj⟩))).2)
        have hzv : z ≠ v := by
          intro hzv
          exact hne (by simp [hz, hzv])
        have hei : e i = {v} := by simp [e, hi]
        have hej : e j = {z} := by simp [e, hj, hz]
        rw [hei, hej]
        exact disjoint_singleton.2 hzv.symm
      · exact (hij (Fin.ext (by omega))).elim

/-- The conjecture holds for $1$-uniform families. -/
@[category test, AMS 5]
theorem aharoni_howard_k_one {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (F : Fin t → Finset (Finset (Fin n)))
    (hF : ∀ i, F i ⊆ univ.powersetCard 1)
    (hcard : ∀ i, max (n.choose 1 - (n - t + 1).choose 1) ((1 * t - 1).choose 1) < (F i).card) :
    HasRainbowMatching F := by
  have hbound : max (n.choose 1 - (n - t + 1).choose 1) ((1 * t - 1).choose 1) = t - 1 := by
    have hle : n - t + 1 ≤ n := by omega
    have hdiff : n - (n - t + 1) = t - 1 := by omega
    simp [Nat.choose_one_right, hdiff]
  refine rainbow_matching_singletons t F hF ?_
  intro i
  have := hcard i
  rw [hbound] at this
  exact this

end AharoniHowardRainbowMatchingConjecture
